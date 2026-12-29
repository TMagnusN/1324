"""Regression tests for the on-disk certificate check. Run from the repo root."""
import io
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import numpy as np

if __package__:
    from . import reconstruct as rc
else:
    import reconstruct as rc


class CertificateChecks(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        # Each live transition crosses the boundary between the two files.
        # The other transition goes to the rejecting sink at index 16.
        settings = patch.multiple(rc, ROOT=root, H=1, S=16, Q=2)
        settings.start()
        self.addCleanup(settings.stop)
        moves = [t for s in range(16) for t in (s ^ 8, 16)] * 2
        packed = sum(t << (16 * k) for k, t in enumerate(moves))
        (root / 'Automaton.lean').write_text(f'{packed:#x} 0x01000100 0x01000100')
        self.vector = np.tile(np.array([[10, 12], [11, 10]], dtype=object), (16, 1, 1))
        self.write_tables(self.vector)
        self.output = io.StringIO()

    def write_tables(self, vector):
        for shard in range(2):
            (rc.ROOT / f'Values{shard:02d}.lean').write_bytes(rc.render(vector, shard).encode())

    def test_verify_only_skips_search(self):
        with patch.object(rc, 'iterate', side_effect=AssertionError), redirect_stdout(self.output):
            rc.main(['--verify-only'])
        self.assertIn('Checked 64 integer inequalities', self.output.getvalue())

    def test_distinct_valid_reconstruction(self):
        with patch.object(rc, 'iterate', return_value=self.vector + 1), redirect_stdout(self.output):
            rc.main([])
        self.assertEqual(self.output.getvalue().count('Checked 64 integer inequalities'), 2)

    def test_exact_match_checks_once_and_exports_both_files(self):
        out = rc.ROOT / 'out'
        with patch.object(rc, 'iterate', return_value=self.vector), redirect_stdout(self.output):
            rc.main(['--out', str(out)])
        self.assertEqual(self.output.getvalue().count('Checked 64 integer inequalities'), 1)
        for name in ('Values00.lean', 'Values01.lean'):
            self.assertEqual((out / name).read_bytes(), (rc.ROOT / name).read_bytes())

    def test_damaged_row_is_rejected_even_with_a_valid_candidate(self):
        path = rc.ROOT / 'Values00.lean'
        path.write_text(rc.HEX.sub('0x0', path.read_text(), count=1))
        with patch.object(rc, 'iterate', return_value=self.vector), redirect_stdout(self.output):
            for args in ([], ['--verify-only']):
                with self.subTest(args=args), self.assertRaisesRegex(ValueError, 'Values00'):
                    rc.main(args)

    def test_consistent_but_invalid_data(self):
        for value, error in [(0, 'positive'), (1 << rc.BITS, 'below'),
                             (4, r'strict integer test failed at \(9, 1, 0\)')]:
            damaged = self.vector.copy()
            damaged[9, 1, 0] = value
            self.write_tables(damaged)
            with self.subTest(value=value), redirect_stdout(self.output):
                with self.assertRaisesRegex(ValueError, error):
                    rc.main(['--verify-only'])

    def test_malformed_layout(self):
        path = rc.ROOT / 'Values01.lean'
        original = path.read_text()
        for text in (original.replace('if x < 24', 'if x < 25', 1),
                     rc.HEX.sub('0', original, count=1)):
            path.write_text(text)
            with self.assertRaisesRegex(ValueError, 'Values01'):
                rc.committed()

    def test_verify_only_rejects_generation_flags(self):
        for args in (['--iterations', '2'], ['--out', str(rc.ROOT / 'out')]):
            with self.subTest(args=args), redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as error:
                    rc.main(['--verify-only', *args])
                self.assertEqual(error.exception.code, 2)
        self.assertFalse((rc.ROOT / 'out').exists())


if __name__ == '__main__':
    unittest.main()
