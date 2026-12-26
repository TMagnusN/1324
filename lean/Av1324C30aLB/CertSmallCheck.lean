-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. This distribution uses new bound parameters and targets Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertMirror
public import Av1324C30aLB.CertForestParams
public import Av1324C30aLB.CertLast
public import Av1324C30aLB.CertLayerRightWL
public import Av1324C30aLB.CertLayerJoinWL
public import Av1324C30aLB.CertLayerPointWL
public import Av1324C30aLB.CertLayerRightWC
public import Av1324C30aLB.CertLayerRightOF
public import Av1324C30aLB.CertLayerJoinWC
public import Av1324C30aLB.CertLayerJoinOF
public import Av1324C30aLB.CertLayerRho
public import Av1324C30aLB.CertLayerMir

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

theorem cert_smallWL_sound :
    (∀ F : PlaneForest, F.size ≤ 10 → ∀ k : Fin 8,
      Y_pt (wCoeff qVal F) (ptsVal k) vVal ≤ ((YsmallData.getD F.size []).getD k.val 0 : ℝ) / (10000000000 : ℝ)) ∧
    (∀ F : PlaneForest, F.size ≤ 9 → ∀ k : Fin 8,
      Y_pt (R_coeff qVal (wCoeff qVal F)) (ptsVal k) vVal ≤ ((YRsmallData.getD F.size []).getD k.val 0 : ℝ) / (10000000000 : ℝ)) ∧
    (∀ m ≤ 10, List.Forall₂ (fun (F : PlaneForest) (y0 : Int) => Y_pt (wCoeff qVal F) (1 - qVal)⁻¹ vVal ≤ (y0 : ℝ) / S_REAL)
      (canonForests m) (y0TableData.getD m [])) := by
  refine smallWL_fast_sound (DEN_Y := 10000000000) qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal
    ptsVal_zero ptsVal_rng (by decide) wlParamsVal_ok wlTableData rlTableData YsmallData YRsmallData y0TableData
    cert_wl0 ?_ ?_ ?_ ?_ ?_ cert_products cert_wl_last
  · intro m hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_rl_0
    · exact cert_rl_1
    · exact cert_rl_2
    · exact cert_rl_3
    · exact cert_rl_4
    · exact cert_rl_5
    · exact cert_rl_6
    · exact cert_rl_7
    · exact cert_rl_8
    · exact cert_rl_9
  · intro m hm₁ hm
    have h : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_wl_1
    · exact cert_wl_2
    · exact cert_wl_3
    · exact cert_wl_4
    · exact cert_wl_5
    · exact cert_wl_6
    · exact cert_wl_7
    · exact cert_wl_8
    · exact cert_wl_9
  · intro m hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_Ysmall_0
    · exact cert_Ysmall_1
    · exact cert_Ysmall_2
    · exact cert_Ysmall_3
    · exact cert_Ysmall_4
    · exact cert_Ysmall_5
    · exact cert_Ysmall_6
    · exact cert_Ysmall_7
    · exact cert_Ysmall_8
    · exact cert_Ysmall_9
  · intro m hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_YRsmall_0
    · exact cert_YRsmall_1
    · exact cert_YRsmall_2
    · exact cert_YRsmall_3
    · exact cert_YRsmall_4
    · exact cert_YRsmall_5
    · exact cert_YRsmall_6
    · exact cert_YRsmall_7
    · exact cert_YRsmall_8
    · exact cert_YRsmall_9
  · intro m hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_y0_0
    · exact cert_y0_1
    · exact cert_y0_2
    · exact cert_y0_3
    · exact cert_y0_4
    · exact cert_y0_5
    · exact cert_y0_6
    · exact cert_y0_7
    · exact cert_y0_8
    · exact cert_y0_9

theorem cert_smallRhoMir_sound :
    ∀ m ≤ 10, List.Forall₂ (fun (F : PlaneForest) (rm : Int) =>
      DerivSummable (OF_coeff qRho F.mirror) (3 / 2) ∧
      (rm : ℝ) / S_REAL ≤ rhoDom ^ F.mirror.size *
        ((5 / 9 : ℝ) * (evalS (OF_coeff qRho F.mirror) (3 / 2)).toReal +
         (1 / 6 : ℝ) * evalDerivRe (OF_coeff qRho F.mirror) (3 / 2)))
      (canonForests m) (rhoMirTableData.getD m []) := by
  have hsrc := smallRhoDom_tables_sound dualParamsVal_ok wRhoSerData cert_wRhoSer
    wcTableData wcRTableData ofTableData ofRTableData rhoTableData cert_wc0 cert_of0
    (fun m hm => by
      have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_wcR_0
      · exact cert_wcR_1
      · exact cert_wcR_2
      · exact cert_wcR_3
      · exact cert_wcR_4
      · exact cert_wcR_5
      · exact cert_wcR_6
      · exact cert_wcR_7
      · exact cert_wcR_8
      · exact cert_wcR_9)
    (fun m hm => by
      have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_ofR_0
      · exact cert_ofR_1
      · exact cert_ofR_2
      · exact cert_ofR_3
      · exact cert_ofR_4
      · exact cert_ofR_5
      · exact cert_ofR_6
      · exact cert_ofR_7
      · exact cert_ofR_8
      · exact cert_ofR_9)
    (fun m hm₁ hm => by
      have h : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_wcS_1
      · exact cert_wcS_2
      · exact cert_wcS_3
      · exact cert_wcS_4
      · exact cert_wcS_5
      · exact cert_wcS_6
      · exact cert_wcS_7
      · exact cert_wcS_8
      · exact cert_wcS_9)
    (fun m hm₁ hm => by
      have h : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_ofS_1
      · exact cert_ofS_2
      · exact cert_ofS_3
      · exact cert_ofS_4
      · exact cert_ofS_5
      · exact cert_ofS_6
      · exact cert_ofS_7
      · exact cert_ofS_8
      · exact cert_ofS_9)
    (fun m hm => by
      have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_rhoS_0
      · exact cert_rhoS_1
      · exact cert_rhoS_2
      · exact cert_rhoS_3
      · exact cert_rhoS_4
      · exact cert_rhoS_5
      · exact cert_rhoS_6
      · exact cert_rhoS_7
      · exact cert_rhoS_8
      · exact cert_rhoS_9)
    cert_rho_last
  intro m hm
  by_cases h10 : m = 10
  · subst m
    exact Keys.finishMirror10 (hsrc 10 le_rfl)
  by_cases h9 : m = 9
  · subst m
    exact Keys.finishMirror9 (hsrc 9 (by omega))
  have hmir : checkMirrorPairing m (rhoTableData.getD m []) (rhoMirTableData.getD m []) (mirLocsData.getD m []) = true := by
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_mir_0
    · exact cert_mir_1
    · exact cert_mir_2
    · exact cert_mir_3
    · exact cert_mir_4
    · exact cert_mir_5
    · exact cert_mir_6
    · exact cert_mir_7
    · exact cert_mir_8
  exact checkMirrorPairing_sound (hsrc m hm) hmir

end Av1324C30aLB
