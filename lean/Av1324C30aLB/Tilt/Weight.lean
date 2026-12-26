module

public import Av1324C30aLB.Tilt.Swap

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

lemma Turn.coeff {i T U} (h : Turn i T U) {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    ∀ k, boost (ENNReal.ofReal (slope q)) (wCoeff q T.mirror) k ≤ wCoeff q U.mirror k := by
  induction h with
  | root =>
    have e1 : chain.mirror = chain := by simp [chain,leaf,PNode.mirror,PlaneForest.mirror]
    have e2 : pair.mirror = pair := by simp [pair,leaf,PNode.mirror,PlaneForest.mirror]
    rw [e1,e2,pair_factor hq hq']
    exact fun _ => le_rfl
  | @inner i C D T _ ih =>
    have hs : ∀ F G : PlaneForest, wCoeff q (PlaneForest.mirror (.node F :: G)) =
        convENN (R_coeff q (wCoeff q G.mirror)) (wCoeff q F.mirror) :=
      fun F G => funext (wCoeff_appendNode hq hq' G.mirror F.mirror)
    rw [hs,hs]
    intro k
    rw [boost_conv_right]
    exact convENN_mono (fun _ => le_rfl) ih _
  | @outer i T U C _ ih =>
    have hs : ∀ F G : PlaneForest, wCoeff q (PlaneForest.mirror (.node F :: G)) =
        convENN (R_coeff q (wCoeff q G.mirror)) (wCoeff q F.mirror) :=
      fun F G => funext (wCoeff_appendNode hq hq' G.mirror F.mirror)
    rw [hs,hs]
    intro k
    rw [boost_conv]
    exact convENN_mono (fun j => (boost_R _ _ _ _).trans (R_coeff_mono q ih j)) (fun _ => le_rfl) _

def factor (q v : ℝ) : ℝ := 1 + slope q * v

lemma Turn.connector {i T U} (h : Turn i T U) {q v : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hqv : q*v < 1) (hv : (1-q)⁻¹ < v) :
    factor q v * (M_enn (q*(1-q)) v T.mirror).toReal ≤
      (M_enn (q*(1-q)) v U.mirror).toReal := by
  have hv0 : 0 < v := lt_trans (inv_pos.mpr (by linarith)) hv
  have hr : ∀ j, boost (ENNReal.ofReal (slope q)) (R_coeff q (wCoeff q T.mirror)) j ≤
      R_coeff q (wCoeff q U.mirror) j :=
    fun j => (boost_R _ _ _ _).trans (R_coeff_mono q (h.coeff hq hq') j)
  have he : evalS (boost (ENNReal.ofReal (slope q)) (R_coeff q (wCoeff q T.mirror))) v ≤
      evalS (R_coeff q (wCoeff q U.mirror)) v :=
    tsum_le_tsum fun j => mul_le_mul_of_nonneg_right (hr j) zero_le
  rw [boost_eval,← M_enn_eq_evalS_R_coeff hq hq',← M_enn_eq_evalS_R_coeff hq hq'] at he
  have hreal := ENNReal.toReal_mono (M_enn_ne_top hq hq' hqv hv _) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.one_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (slope_pos hq hq').le,
    ENNReal.toReal_ofReal hv0.le] at hreal
  exact hreal

lemma Turn.log_gain {i T U} (h : Turn i T U) {q v : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hqv : q*v < 1) (hv : (1-q)⁻¹ < v) :
    Real.log (factor q v) + Real.log (M_enn (q*(1-q)) v T.mirror).toReal ≤
      Real.log (M_enn (q*(1-q)) v U.mirror).toReal := by
  have hp : 0 < factor q v :=
    add_pos zero_lt_one (mul_pos (slope_pos hq hq') (lt_trans (inv_pos.mpr (by linarith)) hv))
  have hM : 0 < (M_enn (q*(1-q)) v T.mirror).toReal := by
    have hW := one_le_evalS_toReal (show 1 ≤ wCoeff q T.mirror 0 by rw [wCoeff_zero])
      (W_enn_ne_top hq hq' hqv hv T.mirror)
    exact lt_of_lt_of_le zero_lt_one (hW.trans (ENNReal.toReal_mono (M_enn_ne_top hq hq' hqv hv _)
      (W_enn_le_M_enn _ _ _)))
  rw [← Real.log_mul hp.ne' hM.ne']
  exact Real.log_le_log (mul_pos hp hM) (h.connector hq hq' hqv hv)

end
end Av1324C30aLB.Tilt
