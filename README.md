# The Stanley–Wilf limit for 1324

[Problem 30a](https://teorth.github.io/optimizationproblems/constants/30a.html) asks for the exponential growth rate of the number of permutations avoiding 1324. The Lean theorem [`stanley_wilf`](lean/Solution.lean) gives

$$
10.758 = \frac{5379}{500} \le C_{30} \le \frac{12477359}{1000000} = 12.477359.
$$

The exact value remains open. The lower bound exceeds the candidate in [PR #1504](https://github.com/teorth/optimizationproblems/pull/1504) by 0.0035.

| Declaration in [Solution.lean](lean/Solution.lean) | Statement |
| --- | --- |
| `stanley_wilf` | The nth roots of the avoidance counts converge to $C_{30}$, which lies in the interval above. |
| `solution` | $S_n(1324) \le (12477359/1000000)^n$ for every natural number $n$. |
| `strict_improvement` | $21509/2000 < C_{30} < 25/2 < 643557/50000$. |

## Replay

The project pins Lean and Mathlib to v4.37.1. From the repository root, run the following commands with [Elan](https://github.com/leanprover/elan) installed.

```sh
cd lean
lake exe cache get
lake build Solution
lake env lean Audit.lean
lake env lean Sanity.lean
```

On Windows, `./lean/replay.ps1 -FetchCache` runs the same checks. [Audit.lean](lean/Audit.lean) prints the avoidance predicates, the theorem statements and the axioms they use. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. [Sanity.lean](lean/Sanity.lean) checks that the verifiers reject perturbed inputs.

## Proof sources

- **Lower bound** — [Leaf insertion](lean/Av1324C30aLB/Extended.lean), [sibling estimates](lean/Av1324C30aLB/LeafBounds.lean), [correlation](lean/Av1324C30aLB/CertChain.lean), [paired entropy estimate](lean/Av1324C30aLB/Tilt/Jensen.lean) and [divergence](lean/Av1324C30aLB/Divergence.lean). The [forest checks](lean/Av1324C30aLB/CertSmallCheck.lean) cover all 23,714 plane forests on at most 10 vertices. The [moment certificates](lean/Av1324C30aLB/CertLPRows.lean) cover sizes 10 through 134 at 8 points.
- **Upper bound** — [Double interleaving](lean/StackBound/Double.lean), [second moment](lean/StackBound/Moment.lean) and [stack certificate](lean/StackBound/Strong.lean). The kernel checks $768 \times 80^2 = 4{,}915{,}200$ inequalities.
- **Limit** — [Limit.lean](lean/StackBound/Limit.lean) establishes convergence. [Interval.lean](lean/StackBound/Interval.lean) combines the upper estimate with divergence of the avoidance series.

## Reproducing the data

The Lean build has no Python dependency. The optional [forest script](search/forests.py) reconstructs the integer bounds and mirror indices. The [automaton search](search/design.py) and [vector reconstruction](search/reconstruct.py) use NumPy and SciPy. The current 768-state automaton was produced by an extended search. The [automaton search](search/design.py) still describes the original 384-state design, while the vector reconstruction rebuilds and checks the current certificate directly from [Automaton.lean](lean/StackBound/Strong/Automaton.lean).

## Attribution and license

The proof builds on [Bevan et al.](https://arxiv.org/abs/1711.10325), [Gu’s forest decomposition](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/0292ca7f6a8c74dbb72514dcba1b4a377e600abb/stanley-wilf-1324/paper/stanley-wilf-1324-bounds.tex), [Du’s Lean formalizations](https://github.com/math-optimization-problems/c30a-stanley-wilf-constant) and [Tiruviluamala’s numerical work](https://github.com/teorth/optimizationproblems/pull/1504). Magnus used GPT-6.3 Astra Persistent for the mathematics, computation, formalization and drafting.

Magnus’s original contributions use the [MIT License](LICENSE). The adapted sources from G. Du retain their Apache-2.0 terms. [NOTICE](lean/NOTICE) lists the upstream revisions and changes.
