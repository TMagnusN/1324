module

public import Av1324C30aLB.Parameters
public import Av1324C30aLB.Extended
public import Av1324C30aLB.SiblingBonus

@[expose] public section

namespace Av1324C30aLB

/-- Lower bounds for inserting a leaf, with a separate bound for a sibling. -/
noncomputable def singleGain : ℝ := (99776 / 100000) * thetaVal
noncomputable def siblingGain : ℝ := (10204 / 10000) * singleGain

lemma leaf_gain :
    (∀ A S T, IsLeafAdd S T → singleGain * H zVal A S ≤ H zVal A T) ∧
    (∀ S T B, IsLeafAdd S T → singleGain * H zVal S B ≤ H zVal T B) := by
  apply prop_leaf_full (μ₀ := 113087513319 / 100000000000) (μ₁ := 38783 / 33783)
    (T2_lo := 1194201549 / 10000000000) (q_eff_lo := 239213081 / 2000000000) <;>
    norm_num [singleGain, thetaVal, t0Val, qVal, zVal]

lemma sibling_gain :
    (∀ A S T, IsLeafSiblingAdd S T → siblingGain * H zVal A S ≤ H zVal A T) ∧
    (∀ S T B, IsLeafSiblingAdd S T → siblingGain * H zVal S B ≤ H zVal T B) := by
  apply prop_sibling (μ₀ := 113087513319 / 100000000000) <;>
    norm_num [siblingGain, singleGain, thetaVal, t0Val, qVal, zVal]

lemma finite_of_chain (hc : GWChain zVal thetaVal qhatVal)
    {z₁ : ℝ} (hz₁ : zVal < z₁)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) :
    Z_enn zVal t0Val vVal ≠ ⊤ := by
  have pos : 0 < qhatVal := lt_of_lt_of_le (by norm_num) qhatVal_bounds.1
  have ht : t0Val = zVal * thetaVal := by
    rw [thetaVal, mul_div_cancel₀ _ zVal_pos.ne']
  have fin := prop_Zfinite_given_chain zVal_pos hz₁ thetaVal_pos ht pos qhatVal_half
    qhatVal_eq (by norm_num [vVal]) harris_slack hc
    (H_enn_ne_top zVal_pos (by norm_num [zVal])) hsum
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top fin

end Av1324C30aLB
