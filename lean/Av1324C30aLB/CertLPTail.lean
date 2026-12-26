-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPBasis

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false

private def crossProducts (i : ℕ) : Bool :=
  let yr := (YRTabData i).getD 0 0
  (List.range 135).all fun j =>
    if 135 ≤ i + 1 + j then
      yr * (YTabData j).getD 0 0 * S_INT * 10000000 ≤
        2407319 * rhoPowLoData.atIndex (i + 1 + j) * 10000000000 * 10000000000
    else true

private lemma check_interval {lo hi : ℕ}
    (h : (List.range (hi - lo)).all (fun j => crossProducts (lo + j)) = true) :
    ∀ i, lo ≤ i → i < hi → crossProducts i = true := by
  intro i h₁ h₂
  simp only [List.all_eq_true, List.mem_range] at h
  have step := h (i - lo) (by omega)
  rwa [show lo + (i - lo) = i by omega] at step

private lemma cross_0 : ∀ i, 0 ≤ i → i < 44 → crossProducts i = true :=
  check_interval (lo := 0) (hi := 44) (by decide +kernel)

private lemma cross_1 : ∀ i, 44 ≤ i → i < 88 → crossProducts i = true :=
  check_interval (lo := 44) (hi := 88) (by decide +kernel)

private lemma cross_2 : ∀ i, 88 ≤ i → i < 132 → crossProducts i = true :=
  check_interval (lo := 88) (hi := 132) (by decide +kernel)

private lemma cross_3 : ∀ i, 132 ≤ i → i < 135 → crossProducts i = true :=
  check_interval (lo := 132) (hi := 135) (by decide +kernel)

lemma cert_KtTables : checkKtTables 10000000000 2407319 10000000 YTabData YRTabData rhoPowLoData = true := by
  unfold checkKtTables
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  rw [List.mem_range] at hi
  change crossProducts i = true
  by_cases h0 : i < 44
  · exact cross_0 i (by omega) h0
  by_cases h1 : i < 88
  · exact cross_1 i (by omega) h1
  by_cases h2 : i < 132
  · exact cross_2 i (by omega) h2
  exact cross_3 i (by omega) hi

end Av1324C30aLB
