-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPProducts
public import Av1324C30aLB.CertLP0
public import Av1324C30aLB.CertLP1
public import Av1324C30aLB.CertLP2
public import Av1324C30aLB.CertLP3
public import Av1324C30aLB.CertLP4
public import Av1324C30aLB.CertLP5

@[expose] public section

namespace Av1324C30aLB

theorem cert_dual_rows : DualRows 10 135 :=
  (DualRows.join (DualRows.join cert_lp_shard0_rows (DualRows.join cert_lp_shard1_rows cert_lp_shard2_rows)) (DualRows.join cert_lp_shard3_rows (DualRows.join cert_lp_shard4_rows cert_lp_shard5_rows)))

theorem cert_lp_rows : ∀ m, 10 ≤ m → m < 135 →
    ∃ row, checkLPRow lpParamsVal APowData HHiData YTabData YRTabData m row = true := by
  intro m lo hi
  obtain ⟨row, checked⟩ := cert_dual_rows m lo hi
  refine ⟨row, ?_⟩
  unfold checkLPRow
  rw [Bool.and_eq_true]
  refine ⟨checked, ?_⟩
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro k hk i hi'
  exact all_products k hk m lo hi i (by omega)

end Av1324C30aLB
