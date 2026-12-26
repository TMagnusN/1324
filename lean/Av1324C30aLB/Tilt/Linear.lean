module

public import Av1324C30aLB.Tilt.Estimate

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

/-- Aggregate the finite paired averages at each blue size and fixed red forest.
The entropy correction pays for the increase from the actual z₀ to z. -/
theorem linear_bound {q v z z₀ L δ w : ℝ}
    (hq : 0 < q) (hq' : q < 1/2) (hqv : q*v < 1) (hv : (1-q)⁻¹ < v)
    (hk : 263/250 ≤ factor q v) (hboost : z ≤ z₀*(1+premium))
    (hz : 0 < z) (hL : 0 < L) (hδ : 0 < δ) (hw : 0 < w) (hw' : w < 1/2)
    (hZ : Z_enn z₀ (q*(1-q)) v ≠ ⊤)
    (hM : ∀ T : PlaneForest, M_enn (q*(1-q)) v T.mirror ≠ ⊤ ∧
      0 < (M_enn (q*(1-q)) v T.mirror).toReal)
    (G : Domino → ℝ) (hs : Summable (fun p => domWeight w p * G p))
    (hscore : ∀ p : Domino, ((p.1.size+p.2.size:ℕ):ℝ) * Real.log L - G p ≤
        Real.log (M_enn (q*(1-q)) v p.1.mirror).toReal +
          Real.log (M_enn (q*(1-q)) v p.2).toReal)
    (hh : premium * S2_re w ≤ bonus * ∑' p, domWeight w p * Occ p) :
    (Real.log (z * L / rhoDom) - δ) * S2_re w ≤
      (∑' p, domWeight w p * G p) + (Z_enn z₀ (q*(1-q)) v).toReal / δ := by
  have hz₀ : 0 < z₀ := by
    have h := hz.trans_le hboost
    unfold premium at h
    linarith only [h]
  let a := Real.log (z * L / rhoDom) - premium - δ
  let F := fun p : Domino => a * ((p.1.size+p.2.size:ℕ):ℝ) - G p
  have he := exp_bound hz₀ hδ hw hw' hZ hM
  have hF : ∀ p, F p ≤ weightScore q v (Real.log (z₀/rhoDom)-δ) p := by
    intro p
    have hmul := mul_le_mul_of_nonneg_right (log_shift hz hz₀ hL hboost)
      (Nat.cast_nonneg (α:=ℝ) (p.1.size+p.2.size))
    dsimp only [F,a,weightScore]
    linarith only [hmul,hscore p]
  have hsum := domWeight_mul_size_tsum hw hw'
  have hocc := (occ_sum hw hw').1
  have key : (fun p => domWeight w p * (F p + bonus * countRightSib chain p.1)) =
      fun p => a * (domWeight w p * ((p.1.size+p.2.size:ℕ):ℝ)) - domWeight w p * G p +
        bonus * (domWeight w p * Occ p) := by
    funext p; unfold F Occ; ring
  have hfin : Summable (fun p => domWeight w p * (F p + bonus * countRightSib chain p.1)) := by
    rw [key]
    exact ((hsum.1.mul_left a).sub hs).add (hocc.mul_left bonus)
  have hle := (rows_entropy hq hq' hqv hv hk hw F hF hfin he.1).trans he.2
  rw [key, ((hsum.1.mul_left a).sub hs).tsum_add (hocc.mul_left bonus),
    (hsum.1.mul_left a).tsum_sub hs, tsum_mul_left, tsum_mul_left, hsum.2] at hle
  unfold a at hle
  linarith only [hle,hh]

end
end Av1324C30aLB.Tilt
