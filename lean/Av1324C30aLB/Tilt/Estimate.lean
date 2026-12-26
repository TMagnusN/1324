module

public import Av1324C30aLB.Tilt.Chain

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

lemma log_shift {z z₀ L : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) (hL : 0 < L)
    (h : z ≤ z₀ * (1 + premium)) :
    Real.log (z * L / rhoDom) ≤ Real.log (z₀/rhoDom) + Real.log L + premium := by
  have hr : 0 < rhoDom := by norm_num [rhoDom]
  have hp : 0 < 1 + premium := by norm_num [premium]
  have e : z * L / rhoDom ≤ z₀ / rhoDom * L * (1 + premium) := by
    rw [show z₀ / rhoDom * L * (1 + premium) = z₀ * (1 + premium) * L / rhoDom by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hL.le) hr.le
  have a := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) hp.ne',Real.log_mul (by positivity) hL.ne'] at a
  exact a.trans (add_le_add_right (by linarith only [Real.log_le_sub_one_of_pos hp]) _)

lemma exp_truncated {z δ w : ℝ} (hz : 0 < z) (hδ : 0 < δ)
    (hw : 0 < w) (hw' : w < 1/2) (n : ℕ) :
    (n:ℝ) * tOfW w ^ n * Real.exp ((Real.log (z/rhoDom)-δ) * n) ≤
      (1/δ) * z ^ n := by
  have hr : 0 < rhoDom := by norm_num [rhoDom]
  have expδ := Real.exp_pos (δ*n)
  have hh : (n:ℝ) ≤ (1/δ) * Real.exp (δ*n) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith only [Real.add_one_le_exp (δ*n)]
  have ht := tOfW_le_rho hw.le hw'.le
  have ht0 := tOfW_pos hw
  have he := mul_le_mul hh (pow_le_pow_left₀ ht0.le ht n) (pow_nonneg ht0.le _) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) ?_
  apply le_of_eq
  rw [show (1/δ) * Real.exp (δ*n) * rhoDom^n *
      Real.exp ((Real.log (z/rhoDom)-δ) * n) =
      (1/δ)*rhoDom^n * (Real.exp (δ*n)*Real.exp ((Real.log (z/rhoDom)-δ)*n)) by ring]
  rw [← Real.exp_add,show δ*n+(Real.log (z/rhoDom)-δ)*n =
      (n:ℝ)*Real.log (z/rhoDom) by ring,
      Real.exp_natCast_mul,Real.exp_log (by positivity),div_pow]
  field_simp

theorem exp_bound {q v z δ w : ℝ} (hz : 0 < z) (hδ : 0 < δ)
    (hw : 0 < w) (hw' : w < 1/2) (hZ : Z_enn z (q*(1-q)) v ≠ ⊤)
    (hM : ∀ T : PlaneForest, M_enn (q*(1-q)) v T.mirror ≠ ⊤ ∧
      0 < (M_enn (q*(1-q)) v T.mirror).toReal) :
    let b := fun p => domWeight w p * Real.exp (weightScore q v (Real.log (z/rhoDom)-δ) p)
    Summable b ∧ (∑' p, b p) ≤ (Z_enn z (q*(1-q)) v).toReal / δ := by
  intro b
  let t := q*(1-q)
  have hnn : ∀ p, 0 ≤ b p := fun p =>
    mul_nonneg (domWeight_nonneg hw p) (Real.exp_pos _).le
  have htotal : (∑' p, ENNReal.ofReal (b p)) ≤
      ENNReal.ofReal ((Z_enn z t v).toReal / δ) := by
    rw [show (Z_enn z t v).toReal / δ = 1/δ * (Z_enn z t v).toReal by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hZ]
    unfold Z_enn
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro p
    have h1 := hM p.1
    have h2 := hM p.2.mirror
    rw [PlaneForest.mirror_mirror] at h2
    set n := p.1.size+p.2.size
    have hr : b p ≤ 1/δ * (z^n * (f p.1 p.2 : ℝ) *
        (M_enn t v p.1.mirror).toReal * (M_enn t v p.2).toReal) := by
      have hh := exp_truncated hz hδ hw hw' n
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (f p.1 p.2))) h1.2.le) h2.2.le
      unfold b weightScore domWeight
      rw [Real.exp_add,Real.exp_add,Real.exp_log h1.2,Real.exp_log h2.2]
      dsimp only [n,t] at he ⊢
      linarith only [he]
    refine (ENNReal.ofReal_le_ofReal hr).trans (le_of_eq ?_)
    have hx := h1.2; have hy := h2.2
    change ENNReal.ofReal (1/δ * (z^n * (f p.1 p.2 : ℝ) *
        (M_enn (q*(1-q)) v p.1.mirror).toReal * (M_enn (q*(1-q)) v p.2).toReal)) = _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hz.le, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal h1.1,
      ENNReal.ofReal_toReal h2.1]
  have hs : Summable b := by
    refine summable_of_sum_le hnn (c := (Z_enn z t v).toReal / δ) ?_
    intro s
    have h := (sum_le_tsum (f:=fun p => ENNReal.ofReal (b p)) s).trans htotal
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn p)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at htotal
  exact ⟨hs,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotal⟩

end
end Av1324C30aLB.Tilt
