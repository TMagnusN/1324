module

public import Av1324C30aLB.Harris

@[expose] public section

namespace Av1324C30aLB

/-- Finite restrictions carrying a positive covariance estimate. The restrictions
need not be nested, as long as they eventually contain each bounded-size forest. -/
def GWFinite (z θ q : ℝ) : Prop :=
  ∀ M : ℕ, ∃ s : ∀ i : ℕ, Finset {S : PlaneForest // S.length = i},
    (∀ i (S : {S : PlaneForest // S.length = i}), S.val.size ≤ M → S ∈ s i) ∧
    (∀ i, ∑ S ∈ s i, nuWeight q i S.val ≤ 1) ∧
    (∀ i (A B : PlaneForest),
      (∑ S ∈ s i, nuWeight q i S.val * H_star z θ A S.val) *
      (∑ S ∈ s i, nuWeight q i S.val * H_star z θ S.val B) ≤
      ∑ S ∈ s i, nuWeight q i S.val * (H_star z θ A S.val * H_star z θ S.val B))

end Av1324C30aLB
