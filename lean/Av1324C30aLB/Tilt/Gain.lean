module

public import Av1324C30aLB.Tilt.Kernel

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

def leaf : PNode := .node []
def chain : PlaneForest := [.node [leaf]]
def pair : PlaneForest := [leaf, leaf]

def slope (q : ℝ) : ℝ := q^2 / (1-2*q)

lemma slope_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) : 0 < slope q :=
  div_pos (pow_pos hq _) (by linarith)

lemma series_ext (a b : Series) (ha : evalS a 1 ≠ ⊤) (hb : evalS b 1 ≠ ⊤)
    (he : ∀ x : ℝ, 0 < x → x < 1 → (evalS a x).toReal = (evalS b x).toReal)
    (h0 : a 0 = b 0) : a = b := by
  have finite : ∀ c : Series, evalS c 1 ≠ ⊤ → ∀ i, c i ≠ ⊤ := by
    intro c h i
    refine ne_top_of_le_ne_top h ?_
    have g := le_tsum (fun j => c j * ENNReal.ofReal (1 : ℝ) ^ j) i
    simpa only [evalS, ENNReal.ofReal_one,one_pow,mul_one] using g
  have zero : ∀ c : Series, (∑' i : ℕ, (c i).toReal * (0:ℝ)^i) = (c 0).toReal := by
    intro c
    rw [tsum_eq_single 0]
    · simp
    · intro i hi; simp [zero_pow hi]
  have hs := nonneg_power_series_coeff_eq (by norm_num : (0:ℝ) < 1)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (evalS_toReal_tsum zero_lt_one ha).1 (evalS_toReal_tsum zero_lt_one hb).1
  have hf : ∀ i, (a i).toReal = (b i).toReal := by
    apply hs
    intro x hx h1
    rcases eq_or_lt_of_le hx with rfl | h
    · rw [zero,zero,h0]
    have g := he x h h1
    rw [(evalS_toReal_tsum h (ne_top_of_le_ne_top ha (evalS_mono hx h1.le))).2,
      (evalS_toReal_tsum h (ne_top_of_le_ne_top hb (evalS_mono hx h1.le))).2] at g
    exact g
  funext i
  exact (ENNReal.toReal_eq_toReal_iff' (finite a ha i) (finite b hb i)).mp (hf i)

lemma leaf_gf {q v : ℝ} (hq : 0 < q) (hq' : q < 1/2) (hv : 0 ≤ v) (hqv : q*v < 1) :
    W_enn q [leaf] v = ENNReal.ofReal (1 - q*v)⁻¹ := by
  change W_enn q (PlaneForest.appendNode [] []) v = _
  rw [W_enn_appendNode hq hq', W_enn_nil, mul_one, evalS_R_coeff_eq hq hq' hv hqv,
    tsum_eq_single 0]
  · simp [wCoeff_nil, K_kern]
  · intro j hj; simp [wCoeff_nil,hj]

lemma chain_gf {q v : ℝ} (hq : 0 < q) (hq' : q < 1/2) (hv : 0 ≤ v) (hqv : q*v < 1) :
    W_enn q chain v = ENNReal.ofReal (1 - q*v)⁻¹ * ENNReal.ofReal (1 - q*v)⁻¹ := by
  change W_enn q (PlaneForest.appendNode [] [leaf]) v = _
  rw [W_enn_appendNode hq hq', leaf_gf hq hq' hv hqv, evalS_R_coeff_eq hq hq' hv hqv,
    tsum_eq_single 0]
  · simp [wCoeff_nil, K_kern]
  · intro j hj; simp [wCoeff_nil,hj]

lemma pair_gf {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) (v : ℝ) :
    W_enn q pair v = evalS (R_coeff q (wCoeff q [leaf])) v := by
  change W_enn q (PlaneForest.appendNode [leaf] []) v = _
  rw [W_enn_appendNode hq hq', W_enn_nil, mul_one]

lemma pair_gf_at_one {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    evalS (R_coeff q (wCoeff q [leaf])) 1 = ENNReal.ofReal (1-2*q)⁻¹ := by
  have hq1 : 0 < 1-q := by linarith
  have hv : q * (1-q)⁻¹ < 1 := by rw [← div_eq_mul_inv,div_lt_iff₀ hq1]; linarith
  rw [evalS_R_coeff_at_one hq hq']
  change _ * W_enn q [leaf] (1-q)⁻¹ = _
  rw [leaf_gf hq hq' (by positivity) hv, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_inv]
  congr 1
  field_simp
  ring

/-- The two-leaf generating series is the unary-chain series times a linear factor. -/
theorem pair_factor {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    wCoeff q pair = boost (ENNReal.ofReal (slope q)) (wCoeff q chain) := by
  have hqv1 : q * 1 < 1 := by linarith
  have fr : evalS (R_coeff q (wCoeff q [leaf])) 1 ≠ ⊤ := by
    rw [pair_gf_at_one hq hq']; exact ENNReal.ofReal_ne_top
  have fp : W_enn q pair 1 ≠ ⊤ := by rwa [pair_gf hq hq']
  have fc : evalS (boost (ENNReal.ofReal (slope q)) (wCoeff q chain)) 1 ≠ ⊤ := by
    rw [boost_eval]
    change _ * W_enn q chain 1 ≠ _
    rw [chain_gf hq hq' zero_le_one hqv1, ENNReal.ofReal_one, mul_one]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine series_ext _ _ fp fc ?_ (by simp [boost,shift,wCoeff_zero])
  intro v hv hv1
  have hqv : q*v < 1 := lt_trans (mul_lt_mul_of_pos_left hv1 hq) hqv1
  have f1 : evalS (wCoeff q [leaf]) v ≠ ⊤ := by
    change W_enn q [leaf] v ≠ _
    rw [leaf_gf hq hq' hv.le hqv]; exact ENNReal.ofReal_ne_top
  have h := evalS_R_coeff_linear_id hq hq' hv.le hqv _ f1
    (ne_top_of_le_ne_top fr (evalS_mono hv.le hv1.le)) fr
  rw [pair_gf_at_one hq hq', ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))] at h
  have b : 0 < 1-q*v := by linarith
  have d : 0 < 1-2*q := by linarith
  have e : evalS (wCoeff q [leaf]) v = ENNReal.ofReal (1-q*v)⁻¹ := leaf_gf hq hq' hv.le hqv
  rw [e, ENNReal.toReal_ofReal (by positivity)] at h
  rw [boost_eval]
  change (W_enn q pair v).toReal = (_ * W_enn q chain v).toReal
  rw [pair_gf hq hq',chain_gf hq hq' hv.le hqv, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (slope_pos hq hq').le,
    ENNReal.toReal_ofReal hv.le, ENNReal.toReal_ofReal (by positivity)]
  have hcoef : v - 1 - q * (1 - q) * v ^ 2 ≠ 0 :=
    ne_of_lt (sub_neg.mpr (lt_trans (sub_neg.mpr hv1) (mul_pos (mul_pos hq (by linarith)) (pow_pos hv _))))
  apply mul_left_cancel₀ hcoef
  rw [eq_sub_of_add_eq h]
  unfold slope
  have bv : 1-v*q ≠ 0 := by rw [mul_comm]; exact b.ne'
  have dq : 1-q*2 ≠ 0 := by rw [mul_comm]; exact d.ne'
  field_simp [bv, dq, b.ne', d.ne']
  ring

end
end Av1324C30aLB.Tilt
