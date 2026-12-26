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
private noncomputable def powerColumn (i : ℕ) : Bool :=
  let x := lamLoData.getD i 0
  let row := lamLoTabData.getD i []
  0 ≤ x && row.getD 0 0 == S_INT &&
  (List.range 135).all fun m =>
    row.getD (m+1) 0 == fdiv (row.getD m 0 * x) S_INT

lemma cert_lamLoTab : checkLamLoTab lamLoData lamLoTabData = true := by
  unfold checkLamLoTab
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  change powerColumn i = true
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases_i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private noncomputable def envelopeAt (m : ℕ) : Bool :=
  let ym := (YTabData m).getD 0 0
  let yHi := cdiv (ym * S_INT) 10000000000
  0 ≤ ym && ym ≤ 10000000000 && deficitOkY cIvData yHi &&
    deficitHiOfY cIvData yHi ≤ envSupLo A_loData lamLoTabData m

private lemma envelope_block {lo hi : ℕ}
    (h : (List.range (hi - lo)).all (fun j => envelopeAt (lo + j)) = true) :
    ∀ i, lo ≤ i → i < hi → envelopeAt i = true := by
  intro i h₁ h₂
  simp only [List.all_eq_true, List.mem_range] at h
  have step := h (i - lo) (by omega)
  rwa [show lo + (i - lo) = i by omega] at step

private lemma envelope_0 : ∀ i, 0 ≤ i → i < 30 → envelopeAt i = true :=
  envelope_block (lo := 0) (hi := 30) (by decide +kernel)

private lemma envelope_1 : ∀ i, 30 ≤ i → i < 60 → envelopeAt i = true :=
  envelope_block (lo := 30) (hi := 60) (by decide +kernel)

private lemma envelope_2 : ∀ i, 60 ≤ i → i < 90 → envelopeAt i = true :=
  envelope_block (lo := 60) (hi := 90) (by decide +kernel)

private lemma envelope_3 : ∀ i, 90 ≤ i → i < 120 → envelopeAt i = true :=
  envelope_block (lo := 90) (hi := 120) (by decide +kernel)

private lemma envelope_4 : ∀ i, 120 ≤ i → i < 136 → envelopeAt i = true :=
  envelope_block (lo := 120) (hi := 136) (by decide +kernel)

lemma cert_envMid :
    checkEnvelopeMid cIvData 10000000000 A_loData lamLoTabData YTabData = true := by
  unfold checkEnvelopeMid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  rw [List.mem_range] at hi
  change envelopeAt i = true
  by_cases h0 : i < 30
  · exact envelope_0 i (by omega) h0
  by_cases h1 : i < 60
  · exact envelope_1 i (by omega) h1
  by_cases h2 : i < 90
  · exact envelope_2 i (by omega) h2
  by_cases h3 : i < 120
  · exact envelope_3 i (by omega) h3
  exact envelope_4 i (by omega) hi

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
