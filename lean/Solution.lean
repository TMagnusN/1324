module

public import StackBound.Upper
public import StackBound.Interval
public import Av1324C30aLB.Main

@[expose] public section

open StackBound Av1324C30aUB Filter
open scoped Topology

/-- The exponential upper bound, with prefactor one. -/
theorem solution (n : ℕ) :
    (Fintype.card {σ : Equiv.Perm (Fin n) // Avoids1324 σ} : ℝ) ≤
      (12477359 / 1000000 : ℝ)^n :=
  upper_all n

/-- The Stanley–Wilf limit for 1324 exists and lies in this rational interval. -/
theorem stanley_wilf :
    Tendsto (fun n : ℕ =>
      (Fintype.card {σ : Equiv.Perm (Fin n) // Avoids1324 σ} : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 C30) ∧
    (5379 / 500 : ℝ) ≤ C30 ∧
    C30 ≤ (12477359 / 1000000 : ℝ) ∧
    ∀ n : ℕ, (Fintype.card {σ : Equiv.Perm (Fin n) // Avoids1324 σ} : ℝ) ≤ C30^n := by
  have h := interval_of_bounds (by norm_num) improved_upper
      Av1324C30aLB.zActual_pos Av1324C30aLB.main_solution
  rw [show Av1324C30aLB.zActual⁻¹ = (5379 / 500 : ℝ) by norm_num [Av1324C30aLB.zActual]] at h
  exact h

/-- Both endpoints are strict improvements over the previous candidates. -/
theorem strict_improvement :
    (21509 / 2000 : ℝ) < C30 ∧ C30 < (25 / 2 : ℝ) ∧ (25 / 2 : ℝ) < 643557 / 50000 :=
  ⟨lt_of_lt_of_le (by norm_num) stanley_wilf.2.1,
   lt_of_le_of_lt stanley_wilf.2.2.1 (by norm_num), by norm_num⟩
