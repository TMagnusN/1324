module

public import Av1324C30aLB.GWFinite
public import Av1324C30aLB.PathProduct

@[expose] public section

namespace Av1324C30aLB
namespace GWFinite

/-- A bound uniform in the finite subsets of each factor passes to the
product of the full sums. This version works even for infinite sums. -/
private lemma exhaust {h : ℕ} {X : Fin h → Type}
    (f : ∀ i, X i → ENNReal) (c b : ENNReal)
    (hb : ∀ t : ∀ i, Finset (X i), c * ∏ i, ∑ a ∈ t i, f i a ≤ b) :
    c * ∏ i, ∑' a, f i a ≤ b := by
  induction h generalizing c with
  | zero => simpa using hb (fun _ => ∅)
  | succ h ih =>
    rw [Fin.prod_univ_succ, ← mul_assoc, tsum_eq_iSup_sum, ENNReal.mul_iSup, ENNReal.iSup_mul]
    refine iSup_le fun s => ih (X := fun i => X i.succ) (fun i => f i.succ) _ ?_
    intro t
    have hs := hb (Fin.cons (α := fun i => Finset (X i)) s t)
    rw [Fin.prod_univ_succ, ← mul_assoc] at hs
    simpa only [Fin.cons_zero, Fin.cons_succ] using hs

private abbrev Level (i : ℕ) := {S : PlaneForest // S.length = i}

private lemma edge_le {z θ q : ℝ} (hθ : 0 < θ) (hq0 : 0 < q) (hq1 : q < 1/2)
    {i j : ℕ} (s : Finset (Level i)) (t : Finset (Level j))
    (E : Finset (Level i × Level j)) (sub : E ⊆ s ×ˢ t) :
    (∑ p ∈ E, ENNReal.ofReal (nuWeight q i p.1.val) *
      ENNReal.ofReal (nuWeight q j p.2.val) * ENNReal.ofReal (H_star z θ p.1.val p.2.val)) ≤
      ENNReal.ofReal (∑ x : s, ∑ y : t,
        nuWeight q i x.val.val * nuWeight q j y.val.val * H_star z θ x.val.val y.val.val) := by
  refine (Finset.sum_le_sum_of_subset sub).trans_eq ?_
  rw [Finset.sum_product, s.sum_subtype (p := fun a => a ∈ s) (fun _ => Iff.rfl)]
  have hprod (x : s) (y : t) : 0 ≤ nuWeight q i x.val.val * nuWeight q j y.val.val :=
    mul_nonneg (nuWeight_nonneg hq0 hq1 _ _) (nuWeight_nonneg hq0 hq1 _ _)
  have hterm (x : s) (y : t) : 0 ≤ nuWeight q i x.val.val * nuWeight q j y.val.val *
      H_star z θ x.val.val y.val.val := mul_nonneg (hprod x y) (H_star_nonneg hθ _ _)
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hterm x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [t.sum_subtype (p := fun a => a ∈ t) (fun _ => Iff.rfl),
    ENNReal.ofReal_sum_of_nonneg fun y _ => hterm x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_mul (hprod x y), ENNReal.ofReal_mul (nuWeight_nonneg hq0 hq1 _ _)]

private lemma cast_val {h : ℕ} (idx : Fin (h+1) → ℕ) (s : ∀ i, Finset (Level i))
    {i j : Fin (h+1)} (e : i = j) (x : s (idx i)) :
    (e ▸ x : ↥(s (idx j))).val.val = x.val.val := by
  cases e
  rfl

/-- Each finite collection of edge terms fits inside one common forest
restriction. The restricted paths inject into all paths. -/
theorem chain {z θ q : ℝ} (fin : GWFinite z θ q) (hθ : 0 < θ)
    (hq0 : 0 < q) (hq1 : q < 1/2) : GWChain z θ q := by
  classical
  intro h hh idx
  let E (i : Fin h) := Level (idx i.castSucc) × Level (idx i.succ)
  let term (i : Fin h) (p : E i) :=
    ENNReal.ofReal (nuWeight q (idx i.castSucc) p.1.val) *
    ENNReal.ofReal (nuWeight q (idx i.succ) p.2.val) *
    ENNReal.ofReal (H_star z θ p.1.val p.2.val)
  let allPaths := (j : Fin (h+1)) → Level (idx j)
  let weight (p : allPaths) :=
    (∏ j, ENNReal.ofReal (nuWeight q (idx j) (p j).val)) *
      ∏ i : Fin h, ENNReal.ofReal (H_star z θ (p i.castSucc).val (p i.succ).val)
  change (∏ i, ∑' p, term i p) ≤ ∑' p, weight p
  rw [← one_mul (∏ i, ∑' p, term i p)]
  apply exhaust term
  intro t
  rw [one_mul]
  let radius (i : Fin h) (p : E i) := max p.1.val.size p.2.val.size
  let M := Finset.univ.sup fun i => (t i).sup (radius i)
  obtain ⟨s, cover, mass, corr⟩ := fin M
  have sub (i : Fin h) : t i ⊆ s (idx i.castSucc) ×ˢ s (idx i.succ) := by
    intro p hp
    have r : radius i p ≤ M :=
      (Finset.le_sup (f := radius i) hp).trans
        (Finset.le_sup (f := fun j => (t j).sup (radius j)) (Finset.mem_univ i))
    exact Finset.mem_product.mpr ⟨cover _ _ (max_le_iff.mp r).1, cover _ _ (max_le_iff.mp r).2⟩
  let X (j : Fin (h+1)) := ↥(s (idx j))
  let w (j : Fin (h+1)) (x : X j) := nuWeight q (idx j) x.val.val
  let g (i : Fin h) (x : X i.castSucc) (y : X i.succ) := H_star z θ x.val.val y.val.val
  have hw (i) (x : X i) : 0 ≤ w i x := nuWeight_nonneg hq0 hq1 _ _
  have hg (i) (x : X i.castSucc) (y : X i.succ) : 0 ≤ g i x y := H_star_nonneg hθ _ _
  have hm (i) : ∑ x, w i x ≤ 1 := by
    unfold w X
    rw [Finset.sum_coe_sort (s (idx i)) (fun x => nuWeight q (idx i) x.val)]
    exact mass (idx i)
  have he := harris_chain X w g hw hm hg (by
    intro i j e x y
    have H := corr (idx i.succ) x.val.val y.val.val
    simp only [Finset.sum_subtype (s (idx i.succ))
      (p := fun a => a ∈ s (idx i.succ)) (fun _ => Iff.rfl)] at H
    simp only [w, g, X, cast_val idx s]
    exact H) hh
  have hp (i : Fin h) (x : X i.castSucc) (y : X i.succ) :
      0 ≤ w i.castSucc x * w i.succ y * g i x y :=
    mul_nonneg (mul_nonneg (hw _ _) (hw _ _)) (hg _ _ _)
  have bound := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_prod_of_nonneg
    fun i _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hp i x y] at bound
  refine (Finset.prod_le_prod fun i _ => edge_le hθ hq0 hq1 _ _ _ (sub i)).trans (bound.trans ?_)
  let embed (t : ∀ j, X j) : allPaths := fun j => (t j).val
  have inj : Function.Injective embed := by
    intro x y e
    funext j
    exact Subtype.ext (congrFun e j)
  have le := tsum_comp_le_tsum_of_injective inj weight
  rw [tsum_fintype] at le
  refine le_trans (le_of_eq ?_) le
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => hw _ _) (Finset.prod_nonneg fun _ _ => hg _ _ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => hw _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => hw _ _,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => hg _ _ _]

end GWFinite
end Av1324C30aLB
