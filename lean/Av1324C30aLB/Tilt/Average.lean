module

public import Av1324C30aLB.Tilt.Entropy
public import Av1324C30aLB.DominoDensity

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

abbrev Domino := PlaneForest × PlaneForest

def rows : (Σ _ : PlaneForest, Σ n : ℕ, ForestOfSize n) ≃ Domino where
  toFun x := (x.2.2.1,x.1)
  invFun x := ⟨x.2,x.1.size,⟨x.1,rfl⟩⟩
  left_inv := by rintro ⟨V,n,T,hT⟩; subst n; rfl
  right_inv _ := rfl

theorem row_sums_le (l r : Domino → ℝ) (hl : Summable l) (hr : Summable r)
    (h : ∀ (V : PlaneForest) (n : ℕ),
      ∑ T : ForestOfSize n, l (T.1,V) ≤ ∑ T : ForestOfSize n, r (T.1,V)) :
    ∑' p, l p ≤ ∑' p, r p := by
  have h1 : Summable (l ∘ rows) := rows.summable_iff.mpr hl
  have h2 : Summable (r ∘ rows) := rows.summable_iff.mpr hr
  rw [← rows.tsum_eq l, ← rows.tsum_eq r]
  change (∑' x, (l ∘ rows) x) ≤ ∑' x, (r ∘ rows) x
  rw [h1.tsum_sigma,h2.tsum_sigma]
  refine h1.sigma.tsum_le_tsum (fun V => ?_) h2.sigma
  have h3 := h1.sigma_factor V
  have h4 := h2.sigma_factor V
  rw [h3.tsum_sigma,h4.tsum_sigma]
  refine h3.sigma.tsum_le_tsum (fun n => ?_) h4.sigma
  rw [tsum_fintype,tsum_fintype]
  exact h V n

lemma row_weights (w : ℝ) (V : PlaneForest) (n : ℕ) (g : Domino → ℝ) :
    ∑ T : ForestOfSize n, domWeight w (T.1,V) * g (T.1,V) =
      ((n+V.size : ℕ) : ℝ) * tOfW w ^ (n+V.size) *
        ∑ x : State n V, g (x.1.1,V) := by
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,card_admWord,nsmul_eq_mul]
  simp only [domWeight,T.2,mul_assoc]

def weightScore (q v a : ℝ) (p : Domino) : ℝ :=
  a * ((p.1.size+p.2.size : ℕ):ℝ) +
    Real.log (M_enn (q*(1-q)) v p.1.mirror).toReal +
    Real.log (M_enn (q*(1-q)) v p.2).toReal

lemma rows_entropy {q v a w : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hqv : q*v < 1) (hv : (1-q)⁻¹ < v) (hk : 263/250 ≤ factor q v)
    (hw : 0 < w) (L : Domino → ℝ) (hl : ∀ p, L p ≤ weightScore q v a p)
    (hs : Summable (fun p => domWeight w p * (L p + bonus * countRightSib chain p.1)))
    (hr : Summable (fun p => domWeight w p * Real.exp (weightScore q v a p))) :
    (∑' p, domWeight w p * (L p + bonus * countRightSib chain p.1)) ≤
      ∑' p, domWeight w p * Real.exp (weightScore q v a p) := by
  refine row_sums_le _ _ hs hr ?_
  intro V n
  rw [row_weights w V n (fun p => L p + bonus * countRightSib chain p.1),
    row_weights w V n (fun p => Real.exp (weightScore q v a p))]
  have hw0 := tOfW_pos hw
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let F : State n V → ℝ := fun x => weightScore q v a (x.1.1,V)
  have gap : ∀ i x y, Partnered i x y → Real.log (263/250) + F x ≤ F y := by
    intro i x y h
    have hx := h.1.log_gain hq hq' hqv hv
    have hlog := Real.log_le_log (by norm_num) hk
    simp only [F,weightScore,h.1.size]
    linarith only [hx,hlog]
  refine le_trans (Finset.sum_le_sum ?_) (entropy F gap)
  intro x _
  exact add_le_add_left (hl _) _

end
end Av1324C30aLB.Tilt
