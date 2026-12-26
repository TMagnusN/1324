module

public import Av1324C30aLB.RightSpine

@[expose] public section

namespace Av1324C30aLB

lemma IsLeafSiblingAdd.mirror {S Sp : PlaneForest} (h : IsLeafSiblingAdd S Sp) :
    IsLeafSiblingAdd S.mirror Sp.mirror := by
  induction h with
  | sib A B =>
    simpa [PlaneForest.mirror_append, PlaneForest.mirror, PNode.mirror, List.append_assoc] using
      IsLeafSiblingAdd.sib B.mirror A.mirror
  | inside A B C Cp _ ih =>
    simpa [PlaneForest.mirror_append, PlaneForest.mirror, PNode.mirror, List.append_assoc] using
      IsLeafSiblingAdd.inside B.mirror A.mirror C.mirror Cp.mirror ih

/-- Move the guaranteed gain per leaf from the function into the activity.
The renormalized function is monotone, so sibling transfer applies at the
larger activity. -/
theorem transfer_sibling_scaled {z μ : ℝ} {G : PlaneForest → ENNReal}
    (hz : 0 < z) (hμ : 0 < μ) (hsmall : z * μ < 3 / 16)
    (hg : ∀ U V, IsLeafAdd U V → ENNReal.ofReal μ * G U ≤ G V)
    {S Sp : PlaneForest} (hs : IsLeafSiblingAdd S Sp) :
    ENNReal.ofReal ((1 - 3 * (z * μ)) / (1 - 4 * (z * μ))) *
      T_op (ENNReal.ofReal z) G S ≤ T_op (ENNReal.ofReal z) G Sp := by
  let a := ENNReal.ofReal μ
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hμ).ne'
  have hfin : a ≠ ⊤ := ENNReal.ofReal_ne_top
  let L := fun U : PlaneForest => a⁻¹ ^ U.size * G U
  have mono : ∀ U V, IsLeafAdd U V → L U ≤ L V := by
    intro U V h
    calc
      L U = a⁻¹ ^ V.size * (a * G U) := by
        rw [h.size, pow_succ, mul_assoc, ← mul_assoc a⁻¹, ENNReal.inv_mul_cancel ha hfin, one_mul]
      _ ≤ L V := mul_le_mul_of_nonneg_left (hg U V h) zero_le
  have scale (U : PlaneForest) :
      T_op (ENNReal.ofReal (z * μ)) L U = T_op (ENNReal.ofReal z) G U := by
    unfold T_op
    apply tsum_congr
    intro p
    dsimp only [L]
    rw [ENNReal.ofReal_mul hz.le, ← mul_assoc, ← mul_pow, mul_assoc, ENNReal.mul_inv_cancel ha hfin,
      mul_one]
  simpa only [scale] using transfer_psi1 (mul_pos hz hμ) hsmall mono hs

/-- An adjacent sibling leaf improves the connector bound on either side. -/
theorem prop_sibling {z μ₀ θsib : ℝ}
    (hz0 : 0 < z) (hz8 : 8 * z < 1)
    (hμ : 1 < μ₀) (hμ0_cond : μ₀ * (μ₀ - 1) / ((2 * μ₀ - 1) ^ 2) ≤ z)
    (hsmall : z * μ₀ < 3 / 16)
    (hθ : θsib ≤ (1 - 3 * (z * μ₀)) / (1 - 4 * (z * μ₀))) :
    (∀ S₁ S Sp, IsLeafSiblingAdd S Sp → θsib * H z S₁ S ≤ H z S₁ Sp) ∧
    (∀ S Sp S₂, IsLeafSiblingAdd S Sp → θsib * H z S S₂ ≤ H z Sp S₂) := by
  have right : ∀ S₁ S Sp, IsLeafSiblingAdd S Sp → θsib * H z S₁ S ≤ H z S₁ Sp := by
    intro S₁ S Sp hs
    let g := fun U : PlaneForest => (f S₁ U : ENNReal)
    have mono : ∀ U V, IsLeafAdd U V → g U ≤ g V :=
      fun _ _ h => Nat.cast_le.mpr (f_mono_right h)
    have hg := fun U V (h : IsLeafAdd U V) =>
      transfer_psi0 hz0 (by linarith) hμ hμ0_cond mono h
    have step := transfer_sibling_scaled hz0 (by linarith : 0 < μ₀) hsmall hg hs
    have bound : ENNReal.ofReal θsib * H_enn (ENNReal.ofReal z) S₁ S ≤
        H_enn (ENNReal.ofReal z) S₁ Sp :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hθ) zero_le).trans step
    by_cases hθ0 : 0 ≤ θsib
    · have realBound := ENNReal.toReal_mono (H_enn_ne_top hz0 hz8 S₁ Sp) bound
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0] at realBound
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hθ0) (H_nonneg z S₁ S)).trans
        (H_nonneg z S₁ Sp)
  refine ⟨right, fun S Sp S₂ h => ?_⟩
  rw [H_mirror_symm z S S₂, H_mirror_symm z Sp S₂]
  exact right _ _ _ h.mirror

end Av1324C30aLB
