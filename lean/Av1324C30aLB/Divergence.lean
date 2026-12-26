-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertChain
public import Av1324C30aLB.Tilt.Jensen
public import Av1324C30aLB.CertFinalCheck

@[expose] public section

namespace Av1324C30aLB

/-- The finite forest estimates imply divergence at every larger activity. -/
theorem divergence (weights : ForestWeightBounds) (mirrors : MirrorBounds)
    (z₁ : ℝ) (hz₁ : zActual < z₁) : ¬ Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n) := by
  intro hsum
  have hZ_fin := cert_Zfinite_of_summable hz₁ hsum
  obtain ⟨deltaF, rho_lo, hdelta_nn, hdeficit, hSmall_dens, hmargin⟩ :=
    cert_envelope_margin weights mirrors
  have hM_all := prop_Mbound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal
    AWeightVal lamVal (smallForestsFinset 10) deltaF hdeficit
  dsimp only at hM_all
  have hA_nn : ∀ i : Fin 7, 0 ≤ AWeightVal i := by
    intro i; fin_cases i <;> (unfold AWeightVal; norm_num)
  have hlam_rng : ∀ i : Fin 7, 0 ≤ lamVal i ∧ lamVal i < 1 := by
    intro i
    exact ⟨(density_at_sample i).1.le, (density_at_sample i).2.1⟩
  have hExp_dens : ∀ i : Fin 7, ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
        (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda (lamVal i) q.1 + Lambda (lamVal i) q.2.mirror)) / S2_re w ≤
          muHiVal i + ε := by
    exact fun i => (density_at_sample i).2.2
  have hM_bound : ∀ T : PlaneForest,
      (M_enn t0Val vVal T.mirror ≠ ⊤) ∧ 0 < (M_enn t0Val vVal T.mirror).toReal ∧
      Real.log (M_enn t0Val vVal T.mirror).toReal ≥
        (T.size : ℝ) * Real.log ((1 - qVal * vVal)⁻¹ * (1 + ((1 - qVal)⁻¹ - 1) * vVal / (vVal - (1 - qVal)⁻¹))) -
        (∑ i : Fin 7, AWeightVal i * Lambda (lamVal i) T) +
        ∑ F ∈ smallForestsFinset 10, deltaF F * countRightSib F.mirror T := by
    intro T
    have hfinM : M_enn t0Val vVal T.mirror ≠ ⊤ :=
      M_enn_ne_top qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal T.mirror
    have hW_pos : 0 < (W_enn qVal T.mirror vVal).toReal :=
      lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal (by rw [wCoeff_zero])
        (W_enn_ne_top qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal T.mirror))
    have hM_pos : 0 < (M_enn t0Val vVal T.mirror).toReal :=
      lt_of_lt_of_le hW_pos (ENNReal.toReal_mono hfinM (W_enn_le_M_enn qVal T.mirror vVal))
    exact ⟨hfinM, hM_pos, hM_all T⟩
  exact Tilt.domino_jensen_contradiction (q := qVal) (v := vVal) (z := zVal) (zActual := zActual)
    qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal
    (by norm_num [Tilt.factor, Tilt.slope, qVal, vVal])
    (by norm_num [zVal, zActual, Tilt.premium])
    (by unfold zVal; norm_num) (by unfold qVal vVal; norm_num) (by unfold qVal vVal; norm_num)
    hZ_fin AWeightVal lamVal muHiVal hA_nn hlam_rng (smallForestsFinset 10) deltaF rho_lo
    hdelta_nn hM_bound hExp_dens hSmall_dens hmargin

end Av1324C30aLB
