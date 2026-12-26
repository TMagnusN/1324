module

public import Av1324C30aLB.TripleProjection
public import Av1324C30aLB.LeafBounds

@[expose] public section

namespace Av1324C30aLB


theorem cert_chain : GWChain zActual thetaVal qhatVal := by
  refine triple_gw_chain thetaVal_pos leaf_gain.1 leaf_gain.2 ?_ ?_ ?_ ?_
    qhatVal_bounds.1 qhatVal_bounds.2
  · simpa only [siblingGain, singleGain, mul_assoc] using sibling_gain.1
  · simpa only [siblingGain, singleGain, mul_assoc] using sibling_gain.2
  · simpa only [thirdGain, singleGain, mul_assoc] using third_gain.1
  · simpa only [thirdGain, singleGain, mul_assoc] using third_gain.2

/-- Summability of the avoidance series would force convergence of Z. -/
theorem cert_Zfinite_of_summable {z₁ : ℝ} (hz₁ : zActual < z₁)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) :
    Z_enn zActual t0Val vVal ≠ ⊤ :=
  finite_of_chain cert_chain hz₁ hsum

end Av1324C30aLB
