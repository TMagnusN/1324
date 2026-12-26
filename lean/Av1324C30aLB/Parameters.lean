module

public import Av1324C30aLB.Harris

@[expose] public section

namespace Av1324C30aLB

noncomputable def qVal : ℝ := ((61574843 : ℝ) / 500000000)
noncomputable def vVal : ℝ := ((13037699 : ℝ) / 5000000)
noncomputable def ptsVal (k : Fin 8) : ℝ :=
  match k.val with
  | 0 => (1 - qVal)⁻¹
  | 1 => ((1263 : ℝ) / 1000)
  | 2 => ((1373 : ℝ) / 1000)
  | 3 => ((1489 : ℝ) / 1000)
  | 4 => ((1599 : ℝ) / 1000)
  | 5 => ((171 : ℝ) / 100)
  | 6 => ((1867 : ℝ) / 1000)
  | _ => ((2059 : ℝ) / 1000)

lemma qVal_pos : 0 < qVal := by unfold qVal; norm_num
lemma qVal_lt_half : qVal < 1 / 2 := by unfold qVal; norm_num
lemma qVal_mul_vVal_lt_one : qVal * vVal < 1 := by unfold qVal vVal; norm_num
lemma rVal_lt_vVal : (1 - qVal)⁻¹ < vVal := by unfold qVal vVal; norm_num
lemma ptsVal_zero : ptsVal ⟨0, by omega⟩ = (1 - qVal)⁻¹ := rfl
lemma ptsVal_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - qVal)⁻¹ < ptsVal k ∧ ptsVal k < vVal := by
  intro k hk; fin_cases k <;> simp_all [ptsVal, qVal, vVal] <;> norm_num

noncomputable def zVal : ℝ := 10000093 / 107580000
noncomputable def zActual : ℝ := 500 / 5379
noncomputable def t0Val : ℝ := qVal * (1 - qVal)
noncomputable def thetaVal : ℝ := t0Val / zActual
noncomputable def qhatVal : ℝ := (1 - Real.sqrt (1 - 4 * (zActual * thetaVal ^ 2))) / 2

lemma zActual_pos : 0 < zActual := by norm_num [zActual]
lemma thetaVal_pos : 0 < thetaVal := by norm_num [thetaVal, t0Val, qVal, zActual]

lemma discriminant_pos : 0 < 1 - 4 * (zActual * thetaVal ^ 2) := by
  norm_num [zActual, thetaVal, t0Val, qVal]

lemma qhatVal_eq : qhatVal * (1 - qhatVal) = zActual * thetaVal ^ 2 := by
  have hs := Real.sq_sqrt discriminant_pos.le
  unfold qhatVal
  nlinarith only [hs]

lemma qhatVal_half : qhatVal < 1 / 2 := by
  have h := Real.sqrt_pos.mpr discriminant_pos
  unfold qhatVal
  linarith

lemma qhatVal_bounds : 1466/10000 ≤ qhatVal ∧ qhatVal ≤ 1472/10000 := by
  have lo : (1466/10000:ℝ) * (1-1466/10000) < zActual * thetaVal ^ 2 := by
    norm_num [zActual, thetaVal, t0Val, qVal]
  have hi : zActual * thetaVal ^ 2 < (1472/10000:ℝ) * (1-1472/10000) := by
    norm_num [zActual, thetaVal, t0Val, qVal]
  have hh := qhatVal_half
  rw [← qhatVal_eq] at lo hi
  constructor
  · by_contra! h
    nlinarith only [lo, mul_pos (sub_pos.mpr h)
      (show 0 < 1 - 1466/10000 - qhatVal by linarith)]
  · by_contra! h
    nlinarith only [hi, mul_pos (sub_pos.mpr h)
      (show 0 < 1 - qhatVal - 1472/10000 by linarith)]

lemma harris_slack : vVal ^ 2 * qhatVal < 1 := by
  have h : zActual * thetaVal ^ 2 < vVal⁻¹ ^ 2 * (1 - vVal⁻¹ ^ 2) := by
    norm_num [thetaVal, t0Val, qVal, vVal, zActual]
  have small : vVal⁻¹ ^ 2 < 1 / 2 := by norm_num [vVal]
  have hv : 0 < vVal ^ 2 := by norm_num [vVal]
  have bound : qhatVal < vVal⁻¹ ^ 2 := by
    by_contra! hge
    have gap : 0 < 1 - qhatVal - vVal⁻¹ ^ 2 := by linarith [qhatVal_half]
    nlinarith only [h, qhatVal_eq, mul_nonneg (sub_nonneg.mpr hge) gap.le]
  have eq : vVal ^ 2 * vVal⁻¹ ^ 2 = 1 := by norm_num [vVal]
  exact (mul_lt_mul_of_pos_left bound hv).trans_eq eq

end Av1324C30aLB
