-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. This distribution uses new bound parameters and targets Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.Parameters
public import Av1324C30aLB.Density
public import Av1324C30aLB.CertSavings
public import Av1324C30aLB.CertLPKernel
public import Av1324C30aLB.CertLPTail
public import Av1324C30aLB.CertLPRows

@[expose] public section

namespace Av1324C30aLB

lemma cert_Ysmall_prefix : ∀ m ≤ 10, YTabData m = YsmallData.getD m [] := by
  have h : (List.range 11).all (fun m => YTabData m == YsmallData.getD m []) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro m hm; exact h m (by omega)

lemma cert_YRsmall_prefix : ∀ m ≤ 9, YRTabData m = YRsmallData.getD m [] := by
  have h : (List.range 10).all (fun m => YRTabData m == YRsmallData.getD m []) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro m hm; exact h m (by omega)

-- One common denominator avoids a separate normalization of every ratio.
private def evaluationNumerators : List Int :=
  [500000000000, 553730973291, 601957740561, 652815058773, 701041826043, 749707018470, 818539768119, 902717398263]

private lemma evaluation_cast (k : Fin 8) :
    ptsVal k = ((evaluationNumerators.getD k.val 0 : Int) : ℝ) / 438425157000 := by
  fin_cases k <;> norm_num [ptsVal, qVal, evaluationNumerators, List.getD]

private lemma evaluation_pairs (k i : Fin 8) (h : k.val < i.val) :
    evaluationNumerators.getD k.val 0 < evaluationNumerators.getD i.val 0 ∧
    (k.val ≠ 0 → evaluationNumerators.getD k.val 0 * S_INT ≤
      (tauStepHiData.getD k.val []).getD i.val 0 * evaluationNumerators.getD i.val 0) := by
  have checks : (List.range 8).all (fun k => (List.range 8).all fun i =>
      if k < i then
        decide (evaluationNumerators.getD k 0 < evaluationNumerators.getD i 0 ∧
          (k ≠ 0 → evaluationNumerators.getD k 0 * S_INT ≤
            (tauStepHiData.getD k []).getD i 0 * evaluationNumerators.getD i 0))
      else true) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range] at checks
  have hki := checks k.val k.isLt i.val i.isLt
  rw [ite_eq_left h, decide_eq_true_eq] at hki
  exact hki

private lemma evaluation_pos (k : Fin 8) : 0 < ptsVal k := by
  by_cases hk : k.val = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk, ptsVal_zero]
    exact inv_pos.mpr (by linarith [qVal_lt_half])
  · exact lt_trans (inv_pos.mpr (by linarith [qVal_lt_half])) (ptsVal_rng k hk).1

private lemma evaluation_ratio (k i : Fin 8) (hk : k.val ≠ 0) (h : k.val < i.val) :
    ((ptsVal k / vVal) / (ptsVal i / vVal)) ^ 64 ≤
      (((lpParamsVal.tau_hi.getD k.val []).getD i.val 0 : Int) : ℝ) / S_REAL := by
  have hv : 0 < vVal := by unfold vVal; norm_num
  have hd : (0 : ℝ) < 438425157000 := by norm_num
  rw [cert_tau_pow k i hk h, div_div_div_cancel_right₀ hv.ne']
  apply intPowHi_sound (div_nonneg (evaluation_pos k).le (evaluation_pos i).le)
  rw [evaluation_cast k, evaluation_cast i, div_div_div_cancel_right₀ hd.ne']
  have hi := evaluation_pos i
  rw [evaluation_cast i] at hi
  have hnum : (0 : ℝ) < (evaluationNumerators.getD i.val 0 : ℝ) :=
    (div_pos_iff_of_pos_right hd).mp hi
  rw [div_le_div_iff₀ hnum S_REAL_pos]
  unfold S_REAL
  exact_mod_cast (evaluation_pairs k i h).2 hk

lemma lpParamsVal_ok : LPParamsOk qVal vVal ptsVal lpParamsVal := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lpParamsVal qVal vVal; norm_num
  · unfold lpParamsVal qVal vVal; norm_num
  · unfold lpParamsVal qVal vVal ptsVal; norm_num
  · intro i; fin_cases i <;> (dsimp only [ivMem, lpParamsVal, ptsVal, qVal, vVal, S_REAL, S_INT, List.getD]; norm_num)
  · intro i j hij
    rw [evaluation_cast i, evaluation_cast j,
        div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 438425157000)]
    exact_mod_cast (evaluation_pairs i j hij).1
  · unfold lpParamsVal qVal vVal S_REAL S_INT; norm_num
  · unfold lpParamsVal qVal S_REAL S_INT; norm_num
  · unfold qVal vVal; norm_num
  · intro k hk; fin_cases k <;> simp_all [ptsVal, lpParamsVal, qVal, vVal, S_REAL, S_INT] <;> norm_num
  · exact evaluation_ratio

noncomputable def XFinalIvData : Iv := (115494162831764, 115494162831765)

noncomputable def rhoLastVal : ℝ :=
  ((1 - qVal * ptsVal ⟨7, by omega⟩)⁻¹ / (1 - qVal * vVal)⁻¹) *
    (1 + ((1 - qVal)⁻¹ - 1) * ptsVal ⟨7, by omega⟩ / (ptsVal ⟨7, by omega⟩ - (1 - qVal)⁻¹)) /
    (1 + ((1 - qVal)⁻¹ - 1) * vVal / (vVal - (1 - qVal)⁻¹))


lemma cert_smallMargin : checkSmallDeltaAndMargin cIvData XFinalIvData A_loData A_hiData
    mu_hi_intData lamLoTabData y0TableData rhoMirTableData = true := by
  unfold checkSmallDeltaAndMargin
  rw [savingsTable]
  decide +kernel

abbrev ForestWeightBounds : Prop :=
  (∀ F : PlaneForest, F.size ≤ 10 → ∀ k : Fin 8,
      Y_pt (wCoeff qVal F) (ptsVal k) vVal ≤ ((YsmallData.getD F.size []).getD k.val 0 : ℝ) / (10000000000 : ℝ)) ∧
    (∀ F : PlaneForest, F.size ≤ 9 → ∀ k : Fin 8,
      Y_pt (R_coeff qVal (wCoeff qVal F)) (ptsVal k) vVal ≤ ((YRsmallData.getD F.size []).getD k.val 0 : ℝ) / (10000000000 : ℝ)) ∧
    (∀ m ≤ 10, List.Forall₂ (fun (F : PlaneForest) (y0 : Int) => Y_pt (wCoeff qVal F) (1 - qVal)⁻¹ vVal ≤ (y0 : ℝ) / S_REAL)
      (canonForests m) (y0TableData.getD m []))

abbrev MirrorBounds : Prop :=
  ∀ m ≤ 10, List.Forall₂ (fun (F : PlaneForest) (rm : Int) =>
      DerivSummable (OF_coeff qRho F.mirror) (3 / 2) ∧
      (rm : ℝ) / S_REAL ≤ rhoDom ^ F.mirror.size *
        ((5 / 9 : ℝ) * (evalS (OF_coeff qRho F.mirror) (3 / 2)).toReal +
         (1 / 6 : ℝ) * evalDerivRe (OF_coeff qRho F.mirror) (3 / 2)))
      (canonForests m) (rhoMirTableData.getD m [])


end Av1324C30aLB
