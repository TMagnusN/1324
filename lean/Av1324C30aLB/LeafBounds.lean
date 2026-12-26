module

public import Av1324C30aLB.Parameters
public import Av1324C30aLB.Extended
public import Av1324C30aLB.ThirdGain

@[expose] public section

namespace Av1324C30aLB

/-- Lower bounds for inserting a leaf, with a separate bound for a sibling. -/
noncomputable def singleGain : ℝ := (9964 / 10000) * thetaVal
noncomputable def siblingGain : ℝ := (10214 / 10000) * singleGain

lemma leaf_gain :
    (∀ A S T, IsLeafAdd S T → singleGain * H zActual A S ≤ H zActual A T) ∧
    (∀ S T B, IsLeafAdd S T → singleGain * H zActual S B ≤ H zActual T B) := by
  apply prop_leaf_full (μ₀ := 113085083261 / 100000000000) (μ₁ := 3879 / 3379)
    (T2_lo := 11939918341 / 100000000000) (q_eff_lo := 11958544447 / 100000000000) <;>
    norm_num [singleGain, thetaVal, t0Val, qVal, zActual]

lemma sibling_gain :
    (∀ A S T, IsLeafSiblingAdd S T → siblingGain * H zActual A S ≤ H zActual A T) ∧
    (∀ S T B, IsLeafSiblingAdd S T → siblingGain * H zActual S B ≤ H zActual T B) := by
  apply prop_sibling_full <;>
    norm_num [siblingGain, singleGain, thetaVal, t0Val, qVal, zActual]

noncomputable def thirdGain : ℝ := (10458 / 10000) * singleGain

lemma third_gain :
    (∀ A S T, IsLeafThirdAdd S T → thirdGain * H zActual A S ≤ H zActual A T) ∧
    (∀ S T B, IsLeafThirdAdd S T → thirdGain * H zActual S B ≤ H zActual T B) := by
  apply prop_sibling_third <;>
    norm_num [thirdGain, singleGain, thetaVal, t0Val, qVal, zActual]

lemma finite_of_chain (hc : GWChain zActual thetaVal qhatVal)
    {z₁ : ℝ} (hz₁ : zActual < z₁)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) :
    Z_enn zActual t0Val vVal ≠ ⊤ := by
  have pos : 0 < qhatVal := lt_of_lt_of_le (by norm_num) qhatVal_bounds.1
  have ht : t0Val = zActual * thetaVal := by
    rw [thetaVal, mul_div_cancel₀ _ zActual_pos.ne']
  have fin := prop_Zfinite_given_chain zActual_pos hz₁ thetaVal_pos ht pos qhatVal_half
    qhatVal_eq (by norm_num [vVal]) harris_slack hc
    (H_enn_ne_top zActual_pos (by norm_num [zActual])) hsum
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top fin

end Av1324C30aLB
