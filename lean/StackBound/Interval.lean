module

public import StackBound.Limit
public import Av1324C30aLB.Defs

@[expose] public section

namespace StackBound
open Av1324C30aUB Filter
open scoped Topology

theorem interval_of_bounds {B : ℝ} (hB : 0 < B) (upper : TargetBound B)
    (lower : Av1324C30aLB.TargetStatement) :
    Tendsto roots atTop (𝓝 C30) ∧
    (53767:ℝ) / 5000 ≤ C30 ∧ C30 ≤ B ∧
    ∀ n : ℕ, S n ≤ C30 ^ n := by
  obtain ⟨lim,pos,ub,hpow⟩ := limit_bound hB upper
  refine ⟨lim, ?_, ub, hpow⟩
  by_contra! bad
  obtain ⟨r,h1,h2⟩ := exists_between bad
  obtain ⟨N,hN⟩ := lower r (pos.trans h1) h2
  have hl : r^(N+1) ≤ S (N+1) := hN (N+1) (by omega)
  have lt : C30^(N+1) < r^(N+1) := pow_lt_pow_left₀ h1 pos.le (by omega)
  exact lt.not_ge (hl.trans (hpow _))

theorem no_prefactor {B : ℝ} (hB : 0 < B) (upper : TargetBound B) :
    ∀ n : ℕ, (Fintype.card (Av1324 n) : ℝ) ≤ B ^ n := by
  obtain ⟨_,pos,ub,hpow⟩ := limit_bound hB upper
  exact fun n => (hpow n).trans (pow_le_pow_left₀ pos.le ub n)

end StackBound
