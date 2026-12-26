-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. This distribution uses new bound parameters and targets Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.Parameters

public import Av1324C30aLB.CertSmallWLData
public import Av1324C30aLB.CertSmallDualData
public import Av1324C30aLB.Chunks

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false
open Chunks

set_option maxHeartbeats 2000000 in
lemma wlParamsVal_ok : WLParamsOk qVal vVal ptsVal wlParamsVal := by
  refine ⟨?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, ?_⟩
  · unfold ivMem wlParamsVal qVal vVal S_REAL S_INT; norm_num
  · unfold ivMem wlParamsVal qVal vVal S_REAL S_INT; norm_num
  · unfold ivMem wlParamsVal qVal S_REAL S_INT; norm_num
  · unfold ivMem wlParamsVal qVal S_REAL S_INT; norm_num
  · intro k hk
    fin_cases k <;> simp_all [ptsVal, wlParamsVal, ivMem, qVal, S_REAL, S_INT] <;> norm_num
  · intro d hd
    have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold ivMem wlParamsVal qVal S_REAL S_INT; dsimp only [List.getD]; norm_num)

lemma dualParamsVal_ok : DualParamsOk dualParamsVal := by
  have hq_br : ivMem qRho qRhoIvData := by
    have h := qRho_bracket (q_lo := (18085763074788 : ℝ) / S_REAL) (q_hi := (18085763074789 : ℝ) / S_REAL)
      (by unfold S_REAL S_INT; norm_num) (by unfold S_REAL S_INT; norm_num) (by unfold S_REAL S_INT; norm_num)
      (by unfold rhoDom S_REAL S_INT; norm_num) (by unfold rhoDom S_REAL S_INT; norm_num)
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  exact buildDualParams_sound hq_br (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cert_wl0 : wlTableData.getD 0 [] = [wlNilNode] := by decide +kernel
lemma cert_wRhoSer : checkWRhoSer dualParamsVal wRhoSerData = true := by decide +kernel
lemma cert_wc0 : wcTableData.getD 0 [] = [wcNilNode] := by decide +kernel
lemma cert_of0 : ofTableData.getD 0 [] = [ofNilNode wRhoSerData] := by decide +kernel

end Av1324C30aLB
