module

public import Av1324C30aLB.ClippedForest

@[expose] public section

namespace Av1324C30aLB.Branched
noncomputable section

variable {q w c y : ℝ} {M n : ℕ}

/-- A lower bound for the mass passed to the next generation. -/
lemma mass_step_lower (hM : 6 ≤ M) (hw : 125108/1000000 ≤ w)
    (hc : 0 ≤ c) (hn : c ≤ mass w (clip M n))
    (hy : y ≤ 125108/1000000 * ∑ i ∈ Finset.range 7, c^i) :
    y ≤ mass w (clip M (n+1)) := by
  rw [clip, mass_children]
  refine hy.trans (mul_le_mul hw ?_ (Finset.sum_nonneg fun i _ => pow_nonneg hc i)
    (by linarith))
  refine (Finset.sum_le_sum (s := Finset.range 7)
    (fun i _ => pow_le_pow_left₀ hc hn i)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega)) (fun i _ _ => pow_nonneg (hc.trans hn) i)

/-- Four unrestricted generations separate the mass from its one-node minimum. -/
lemma mass_four (hM : 6 ≤ M) (hw : 125108/1000000 ≤ w)
    (hn : w ≤ mass w (clip M n)) :
    14655/100000 ≤ mass w (clip M (n+4)) := by
  have h₁ : 142998/1000000 ≤ mass w (clip M (n+1)) :=
    mass_step_lower hM hw (by norm_num) (hw.trans hn) (by norm_num [Finset.sum_range_succ])
  have h₂ : 145983/1000000 ≤ mass w (clip M (n+2)) :=
    mass_step_lower hM hw (by norm_num) h₁ (by norm_num [Finset.sum_range_succ])
  have h₃ : 146493/1000000 ≤ mass w (clip M (n+3)) :=
    mass_step_lower hM hw (by norm_num) h₂ (by norm_num [Finset.sum_range_succ])
  exact mass_step_lower hM hw (by norm_num) h₃ (by norm_num [Finset.sum_range_succ])

/-- Covariance for two multiples of the same terminal weight. -/
lemma common_tilt (A : Finset PNode) (w : ℝ) (hw : 0 ≤ w) (u : PNode → ℝ)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ t ∈ A, w^t.size * (u t * x)) * (∑ t ∈ A, w^t.size * (u t * y)) ≤
    mass w A * (∑ t ∈ A, w^t.size * (u t * x * (u t * y))) := by
  have hnn : 0 ≤ ∑ t ∈ A, ∑ v ∈ A, w^t.size * w^v.size * (u t - u v)^2 :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hw _) (pow_nonneg hw _)) (sq_nonneg _)
  have he (t v : PNode) : w^t.size * w^v.size * (u t - u v)^2 =
      w^t.size * (w^v.size * u v^2) + w^t.size * u t^2 * w^v.size -
      (w^t.size * u t) * (w^v.size * u v) - (w^t.size * u t) * (w^v.size * u v) := by ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hnn
  have h₀ : (∑ t ∈ A, w^t.size * u t) * (∑ t ∈ A, w^t.size * u t) ≤
      mass w A * (∑ t ∈ A, w^t.size * u t^2) := by
    unfold mass
    linarith only [hnn]
  have he' (t : PNode) : w^t.size * (u t * x * (u t * y)) =
      w^t.size * u t^2 * (x*y) := by ring
  simp_rw [he', ← mul_assoc, ← Finset.sum_mul]
  rw [mul_mul_mul_comm]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h₀ (mul_nonneg hx hy)

end
end Av1324C30aLB.Branched
