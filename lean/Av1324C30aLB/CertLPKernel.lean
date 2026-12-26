-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPData

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false

lemma cert_APow : checkAPowTable lpParamsVal.a_iv APowData = true := by decide +kernel
lemma cert_HHi : checkHHiTable lpParamsVal APowData HHiData = true := by decide +kernel
lemma cert_rhoPowLo : checkRhoPowLo rhoIvData.1 rhoPowLoData = true := by decide +kernel
lemma cert_lamLoTab : checkLamLoTab lamLoData lamLoTabData = true := by decide +kernel
lemma cert_envMid : checkEnvelopeMid cIvData 10000000000 A_loData lamLoTabData YTabData = true := by decide +kernel
lemma cert_envTail : checkEnvelopeTail cIvData KtHiData YTailHiData A_loData lamOverRhoLoData geRhoMaskData = true := by decide +kernel

lemma cert_tau_pow : ∀ k i : Fin 8, k.val ≠ 0 → k.val < i.val →
    (lpParamsVal.tau_hi.getD k.val []).getD i.val 0 = intPowHi ((tauStepHiData.getD k.val []).getD i.val 0) 64 := by
  have h : (List.range 8).all (fun k => (List.range 8).all fun i =>
      if 0 < k && k < i then (lpParamsVal.tau_hi.getD k []).getD i 0 == intPowHi ((tauStepHiData.getD k []).getD i 0) 64 else true) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range] at h
  intro k i hk0 hlt
  have hki := h k.val k.isLt i.val i.isLt
  have hc : (0 < k.val && k.val < i.val) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [hc] at hki; simp only [↓reduceIte, beq_iff_eq] at hki; exact hki

end Av1324C30aLB
