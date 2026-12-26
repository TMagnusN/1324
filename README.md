# Problem 30a · Stanley–Wilf limit for 1324

**Lean 4.37.1 and Mathlib v4.37.1** · [problem statement and comparison table](https://teorth.github.io/optimizationproblems/constants/30a.html)

The checked interval is **53767/5000 ≤ C₃₀ ≤ 6244981/500000**, or **10.7534 ≤ C₃₀ ≤ 12.489962**. The exact value remains open.

| Lean entry point | Result |
| --- | --- |
| [Solution.lean](lean/Solution.lean) · `solution` | For every natural n the count of 1324 avoiders is at most (6244981/500000)ⁿ. |
| [Solution.lean](lean/Solution.lean) · `stanley_wilf` | Convergence of the nth roots of that count, both rational endpoints, and Sₙ ≤ C₃₀ⁿ. |
| [StackBound/Compact.lean](lean/StackBound/Compact.lean) | A shorter standalone upper-bound replay at 639/50 = 12.78. |
| [Audit.lean](lean/Audit.lean) | Prints the avoidance predicate, theorem signatures and axiom dependencies. |
| [Sanity.lean](lean/Sanity.lean) | Kernel checks on a valid row, a smaller failed bound, corrupted tables, and an invalid lower margin. |

## Replay

On Windows, from this folder with [Elan](https://github.com/leanprover/elan) installed, run `./lean/replay.ps1 -FetchCache` the first time. For later runs use `./lean/replay.ps1`. The optional switches `-Quick` and `-Fresh` select the compact upper theorem and an additional full kernel replay respectively. The cache and compiled packages stay local to the Lean project by default in this script.

With Lake on other platforms, run the following from the `lean` directory. The first command fetches the Mathlib cache. The last replays the entire imported environment, including Mathlib, with Lean's kernel and can take longer than the build.

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
lake env lean Sanity.lean
lake env leanchecker --fresh -v Solution
```

For a short upper-only run, use `lake build StackBound.Compact` followed by `lake env lean QuickAudit.lean`. The full upper certificate has 384 × 80 × 80 = 2,457,600 rows in 96 proof modules. Parallelism is limited by the generated import chains. The tables are part of the source. Lean checks the inequalities using `decide +kernel`. The audited theorem dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance

[NOTICE](lean/NOTICE) records the Apache-licensed excerpts from G. Du's upper-bound proof and the adapted lower-bound formalization. The degree-word and stack results are in [Degrees](lean/StackBound/Degrees.lean), [Layout](lean/StackBound/Layout.lean), [Safety](lean/StackBound/Safety.lean), [Double](lean/StackBound/Double.lean) and [Moment](lean/StackBound/Moment.lean). The certificate checkers are in [Rational](lean/StackBound/Rational.lean), [Sparse](lean/StackBound/Sparse.lean) and [Packed](lean/StackBound/Packed.lean). The lower certificate covers all 6,918 plane forests of size at most 9. Its [integer labels](lean/Av1324C30aLB/ForestKeys.lean) and [segmented margin check](lean/Av1324C30aLB/CertSavings.lean) are proved in Lean. See [Interpolation](lean/StackBound/Interpolation.lean) and [CertFinalCheck](lean/Av1324C30aLB/CertFinalCheck.lean) for the two lower-bound parameter choices. [Limit](lean/StackBound/Limit.lean) and [Interval](lean/StackBound/Interval.lean) connect the results to the limit.

The project draws on the [staircase and domino decomposition](https://arxiv.org/abs/1711.10325), [Gu's colouring and forest framework](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/0292ca7f6a8c74dbb72514dcba1b4a377e600abb/stanley-wilf-1324/paper/stanley-wilf-1324-bounds.tex), and the [earlier joint-moment approach](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_30a_v2). Magnus developed the formalization with assistance from GPT-6.3 Astra Persistent.

## Optional search tools

Lean builds directly from the supplied sources. These commands reproduce the numerical search and data generation separately. The tested environment was Python 3.14.4, NumPy 2.4.6, and SciPy 1.18.0. Floating-point iteration may vary across platforms.

* `python search/design.py` starts from uncompressed stacks and short unary codes, runs the state selection and splitting search, and compares the resulting masks and transitions with the Lean machine.
* `python search/reconstruct.py` reads that machine, recomputes the vector from an all-ones start, checks the integer inequalities, and compares all 48 generated value files with the supplied sources.
* `python search/forests.py` uses only the standard library and reconstructs the four small-forest certificate outputs, including the mirror indices, with integer interval operations.

## License

Magnus’s original contributions are available under the [MIT License](LICENSE). Files adapted from G. Du in [C30aV2](lean/C30aV2/LICENSE) and [Av1324C30aLB](lean/Av1324C30aLB/LICENSE) retain their Apache-2.0 notices. See [NOTICE](lean/NOTICE) for the upstream commits and changes.
