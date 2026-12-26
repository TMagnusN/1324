module

public import Av1324C30aLB.StrongAssociation
public import Av1324C30aLB.LeafBounds

@[expose] public section

namespace Av1324C30aLB


theorem cert_chain : GWChain zVal thetaVal qhatVal := by
  refine sibling_gw_chain thetaVal_pos leaf_gain.1 leaf_gain.2 ?_ ?_
    qhatVal_bounds.1 qhatVal_bounds.2
  · simpa only [siblingGain, singleGain, mul_assoc] using sibling_gain.1
  · simpa only [siblingGain, singleGain, mul_assoc] using sibling_gain.2

/-- Summability of the avoidance series would force convergence of Z. -/
theorem cert_Zfinite_of_summable {z₁ : ℝ} (hz₁ : zVal < z₁)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) :
    Z_enn zVal t0Val vVal ≠ ⊤ :=
  finite_of_chain cert_chain hz₁ hsum

end Av1324C30aLB
