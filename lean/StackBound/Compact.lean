module

public import StackBound.Moment
public import StackBound.Limit
public import StackBound.Small

@[expose] public section

namespace StackBound.Quick
open StackBound Av1324C30aUB

theorem compactVerified : Verified Small.automaton Small.vector 639 50 :=
  ⟨Small.legal, by decide, by decide, Small.table⟩

/-- A kernel-checked exponential bound for the 1324 avoidance sequence. -/
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (Fintype.card {σ : Equiv.Perm (Fin n) // Avoids1324 σ} : ℝ) ≤ C * (639/50 : ℝ)^n :=
  compactVerified.target

open Filter
open scoped Topology

/-- The limit itself, with no external assumption of existence. -/
theorem stanley_wilf :
    Tendsto (fun n : ℕ =>
      (Fintype.card {σ : Equiv.Perm (Fin n) // Avoids1324 σ} : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 C30) ∧
    0 < C30 ∧ C30 ≤ (639/50 : ℝ) ∧
    ∀ n : ℕ, (Fintype.card {σ : Equiv.Perm (Fin n) // Avoids1324 σ} : ℝ) ≤ C30^n :=
  limit_bound (by norm_num) solution

end StackBound.Quick
