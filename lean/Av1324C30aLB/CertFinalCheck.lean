-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertNumerics

@[expose] public section

namespace Av1324C30aLB

lemma cert_rhoLast_bounds : ivMem rhoLastVal rhoIvData ∧ 0 < rhoLastVal ∧ rhoLastVal < 1 := by
  unfold ivMem rhoLastVal rhoIvData ptsVal qVal vVal S_REAL S_INT; norm_num

lemma tail_multiplier : ((2407319 : ℝ) / (10000000 : ℝ)) * rhoLastVal ^ 135 ≤ (YTailHiData : ℝ) / S_REAL := by
    have hpow := intPowHi_sound (le_of_lt cert_rhoLast_bounds.2.1) cert_rhoLast_bounds.1.2 135
    have hKt_le : ((2407319 : ℝ) / (10000000 : ℝ)) ≤ (KtHiData : ℝ) / S_REAL := by unfold KtHiData S_REAL S_INT; norm_num
    have hKt_nn : (0 : ℝ) ≤ ((2407319 : ℝ) / (10000000 : ℝ)) := by norm_num
    have hmul := mul_le_mul hKt_le hpow (pow_nonneg (le_of_lt cert_rhoLast_bounds.2.1) 135) (le_trans hKt_nn hKt_le)
    have hchk_yt : cdiv (KtHiData * intPowHi rhoIvData.2 135) S_INT ≤ YTailHiData := by decide +kernel
    have hS := S_REAL_pos
    have hrew : (KtHiData : ℝ) / S_REAL * ((intPowHi rhoIvData.2 135 : Int) : ℝ) / S_REAL = ((KtHiData * intPowHi rhoIvData.2 135 : Int) : ℝ) / (S_INT : ℝ) / S_REAL := by push_cast; unfold S_REAL; ring
    have hstep1 : (KtHiData : ℝ) / S_REAL * (((intPowHi rhoIvData.2 135 : Int) : ℝ) / S_REAL) ≤ ((cdiv (KtHiData * intPowHi rhoIvData.2 135) S_INT : Int) : ℝ) / S_REAL := by
      rw [← mul_div_assoc, hrew]; exact div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS)
    exact le_trans hmul (le_trans hstep1 (div_le_div_of_nonneg_right (by exact_mod_cast hchk_yt) (le_of_lt hS)))

variable (cert_smallWL_sound : ForestWeightBounds)
include cert_smallWL_sound

lemma cert_Kt_tail_bound :
    ∀ F : PlaneForest, 135 ≤ F.size → Y_pt (wCoeff qVal F) (1 - qVal)⁻¹ vVal ≤ (2407319 : ℝ) / 10000000 * rhoLastVal ^ F.size := by
  have hAPow := checkAPowTable_sound lpParamsVal_ok.2.2.2.2.2.2.2.2.1 cert_APow
  have hHHi := checkHHiTable_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow cert_HHi
  have hSWL := cert_smallWL_sound
  have hLP := lp_tables_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow hHHi
    (fun F hF k => by rw [cert_Ysmall_prefix F.size hF]; exact hSWL.1 F (by omega) k)
    (fun F hF k => by rw [cert_YRsmall_prefix F.size hF]; exact hSWL.2.1 F (by omega) k)
    cert_lp_rows
  have hRhoPow := checkRhoPowLo_sound cert_rhoLast_bounds.1.1 cert_rhoPowLo
  exact kt_tables_sound (DEN_Y := 10000000000) (Kt_num := 2407319) (Kt_den := 10000000) (Y_tail := (YTailHiData : ℝ) / S_REAL)
    qVal_pos qVal_lt_half qVal_mul_vVal_lt_one ptsVal_zero
    (ptsVal_rng ⟨7, by omega⟩ (by simp)).1 (ptsVal_rng ⟨7, by omega⟩ (by simp)).2
    (fun F hF => by have h := hLP.1 F hF ⟨0, by omega⟩; rw [ptsVal_zero] at h; exact h)
    (fun F hF => by have h := hLP.2 F hF ⟨0, by omega⟩; rw [ptsVal_zero] at h; exact h)
    (fun j hj => (hRhoPow j hj).2) cert_KtTables
    (by unfold ptsVal qVal; norm_num)
    cert_rhoLast_bounds.2.2
    (by unfold YTailHiData S_REAL S_INT; norm_num)
    tail_multiplier
    (by unfold ptsVal qVal vVal YTailHiData S_REAL S_INT; norm_num)

lemma cert_Y0_mid_bound :
    ∀ F : PlaneForest, F.size ≤ 135 → Y_pt (wCoeff qVal F) (1 - qVal)⁻¹ vVal ≤ ((YTabData F.size).getD 0 0 : ℝ) / (10000000000 : ℝ) := by
  have hAPow := checkAPowTable_sound lpParamsVal_ok.2.2.2.2.2.2.2.2.1 cert_APow
  have hHHi := checkHHiTable_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow cert_HHi
  have hSWL := cert_smallWL_sound
  have hLP := lp_tables_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow hHHi
    (fun F hF k => by rw [cert_Ysmall_prefix F.size hF]; exact hSWL.1 F (by omega) k)
    (fun F hF k => by rw [cert_YRsmall_prefix F.size hF]; exact hSWL.2.1 F (by omega) k)
    cert_lp_rows
  intro F hF; have h := hLP.1 F hF ⟨0, by omega⟩; rw [ptsVal_zero] at h; exact h


theorem cert_envelope_margin (cert_smallRhoMir_sound : MirrorBounds) :
    ∃ (deltaF rho_lo : PlaneForest → ℝ),
      (∀ F ∈ smallForestsFinset 10, 0 ≤ deltaF F) ∧
      (∀ L : PlaneForest,
        let r := (1 - qVal)⁻¹
        let c := (r - 1) * vVal / (vVal - r)
        let y := Y_pt (wCoeff qVal L) r vVal
        Real.log (1 + c * y / (1 + c * (1 - y))) ≤
          (∑ i : Fin 7, AWeightVal i * lamVal i ^ L.size) - (if L ∈ smallForestsFinset 10 then deltaF L else 0)) ∧
      (∀ F ∈ smallForestsFinset 10, ∀ ε : ℝ, 0 < ε →
        ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
          rho_lo F - ε ≤
            (∑' p : PlaneForest × PlaneForest, domWeight w p * (countRightSib F.mirror p.1 + countRightSib F.mirror p.2.mirror)) / S2_re w) ∧
      ((∑ i : Fin 7, AWeightVal i * muHiVal i) - (∑ F ∈ smallForestsFinset 10, deltaF F * rho_lo F) <
        Real.log (zVal * (1 - qVal * vVal)⁻¹ * (1 + ((1 - qVal)⁻¹ - 1) * vVal / (vVal - (1 - qVal)⁻¹)) / rhoDom)) := by
  have hlam_lo : ∀ i : Fin 7, ((lamLoData.getD i.val 0 : Int) : ℝ) / S_REAL ≤ lamVal i := by
    intro i
    fin_cases i <;> norm_num [lamVal, sample, hFun, rhoDom, lamLoData, S_REAL, S_INT, List.getD]
  have hlamTab := checkLamLoTab_sound hlam_lo cert_lamLoTab
  have hmask_ok : ∀ i : Fin 7, geRhoMaskData.getD i.val false = true →
      rhoLastVal ≤ lamVal i ∧ 0 ≤ lamOverRhoLoData.getD i.val 0 ∧
      ((lamOverRhoLoData.getD i.val 0 : Int) : ℝ) / S_REAL ≤ lamVal i / rhoLastVal := by
    intro i hi
    fin_cases i
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · norm_num [lamVal, sample, hFun, rhoDom, rhoLastVal, ptsVal, qVal, vVal,
        lamOverRhoLoData, S_REAL, S_INT, List.getD]
  exact envelope_and_margin_sound (z := zVal) (q := qVal) (v := vVal) (rho_last := rhoLastVal)
    (K_t := (2407319 : ℝ) / 10000000) (Y_tail := (YTailHiData : ℝ) / S_REAL)
    (c_iv := cIvData) (X_final_iv := XFinalIvData) (DEN_Y := 10000000000) (Kt_hi := KtHiData) (Y_tail_hi := YTailHiData)
    (A_w := AWeightVal) (lam := lamVal) (mu_hi := muHiVal)
    (A_lo := A_loData) (A_hi := A_hiData) (mu_hi_int := mu_hi_intData) (lamOverRhoLo := lamOverRhoLoData)
    (geRhoMask := geRhoMaskData) (lamLoTab := lamLoTabData) (YTab := YTabData)
    (y0Table := y0TableData) (rhoMirTable := rhoMirTableData)
    qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal
    (by unfold ivMem cIvData qVal vVal S_REAL S_INT; norm_num) (by decide)
    (by unfold zVal qVal vVal rhoDom; norm_num)
    (by unfold ivMem XFinalIvData zVal qVal vVal rhoDom S_REAL S_INT; norm_num)
    cert_rhoLast_bounds.2.1 cert_rhoLast_bounds.2.2
    (by norm_num) (by unfold KtHiData S_REAL S_INT; norm_num)
    (le_refl _) tail_multiplier
    (fun i => by fin_cases i <;> norm_num [AWeightVal, A_loData, S_REAL, S_INT, List.getD])
    (fun i => by fin_cases i <;> norm_num [AWeightVal, A_hiData, S_REAL, S_INT, List.getD])
    (fun i => by
      fin_cases i <;>
        norm_num [muHiVal, sample, hFun, rhoDom, mu_hi_intData, S_REAL, S_INT, List.getD])
    (fun i => (density_at_sample i).1.le)
    hlamTab hmask_ok
    (cert_Y0_mid_bound cert_smallWL_sound) (cert_Kt_tail_bound cert_smallWL_sound)
    cert_smallWL_sound.2.2 cert_smallRhoMir_sound
    cert_envMid cert_envTail cert_smallMargin

end Av1324C30aLB
