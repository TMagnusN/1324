module

public import StackBound.Limit
public import Av1324C30aLB.Defs

@[expose] public section

namespace StackBound
open Av1324C30aUB Filter
open scoped Topology

/-- The lower proof excludes convergence of the avoidance series beyond z.
The upper proof supplies the limit and a power bound for each n. -/
theorem interval_of_bounds {B z : ℝ} (hB : 0 < B) (upper : TargetBound B)
    (hz : 0 < z) (lower : ∀ r : ℝ, z < r →
      ¬ Summable (fun n : ℕ => (Av1324C30aLB.avCount n : ℝ) * r ^ n)) :
    Tendsto roots atTop (𝓝 C30) ∧ z⁻¹ ≤ C30 ∧ C30 ≤ B ∧
      ∀ n : ℕ, S n ≤ C30 ^ n := by
  obtain ⟨lim, pos, ub, hpow⟩ := limit_bound hB upper
  refine ⟨lim, ?_, ub, hpow⟩
  by_contra! bad
  have hzC : z < 1 / C30 := by
    rw [lt_div_iff₀ pos, mul_comm]
    rwa [← lt_div_iff₀ hz, one_div]
  obtain ⟨r, hr, hr'⟩ := exists_between hzC
  have hr0 := hz.trans hr
  have hCr : C30 * r < 1 := by rwa [mul_comm, ← lt_div_iff₀ pos]
  apply lower r hr
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    (summable_geometric_of_lt_one (by positivity) hCr)
  intro n
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hpow n) (pow_nonneg hr0.le _)

end StackBound
