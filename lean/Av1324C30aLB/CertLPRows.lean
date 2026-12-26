-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLP0
public import Av1324C30aLB.CertLP1
public import Av1324C30aLB.CertLP2
public import Av1324C30aLB.CertLP3
public import Av1324C30aLB.CertLP4
public import Av1324C30aLB.CertLP5

@[expose] public section

namespace Av1324C30aLB

theorem cert_lp_rows : ValidRows 10 135 :=
  (ValidRows.join (ValidRows.join cert_lp_shard0_rows (ValidRows.join cert_lp_shard1_rows cert_lp_shard2_rows)) (ValidRows.join cert_lp_shard3_rows (ValidRows.join cert_lp_shard4_rows cert_lp_shard5_rows)))

end Av1324C30aLB
