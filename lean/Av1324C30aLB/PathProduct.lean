module

public import Mathlib.Algebra.BigOperators.Fin
public import Av1324C30aLB.Defs

@[expose] public section

namespace Av1324C30aLB
namespace PathProduct

/-- Weighted sum of the path, with an extra factor at the first vertex. -/
noncomputable def pathSum {n : ℕ} {X : Fin (n+1) → Type} [∀ i, Fintype (X i)]
    (w : ∀ j, X j → ℝ) (g : ∀ i : Fin n, X i.castSucc → X i.succ → ℝ)
    (f : X 0 → ℝ) : ℝ :=
  ∑ t : ∀ j, X j, (∏ j, w j (t j)) * (f (t 0) * ∏ i, g i (t i.castSucc) (t i.succ))

lemma nil {X : Fin 1 → Type} [∀ i, Fintype (X i)]
    (w : ∀ j, X j → ℝ) (g : ∀ i : Fin 0, X i.castSucc → X i.succ → ℝ)
    (f : X 0 → ℝ) :
    pathSum w g f = ∑ x, w 0 x * f x := by
  unfold pathSum
  rw [← Equiv.sum_comp (Fin.consEquiv X), Fintype.sum_prod_type]
  simp

variable {n : ℕ} {X : Fin (n+2) → Type} [∀ i, Fintype (X i)]
  (w : ∀ j, X j → ℝ) (g : ∀ i : Fin (n+1), X i.castSucc → X i.succ → ℝ)

/-- Removing the first vertex leaves its incident edge as the new boundary factor. -/
lemma cons (f : X 0 → ℝ) :
    pathSum w g f =
      ∑ x, w 0 x * f x *
        pathSum (X := fun j : Fin (n+1) => X j.succ) (fun j => w j.succ)
          (fun i : Fin n => g i.succ) (g 0 x) := by
  unfold pathSum
  rw [← Equiv.sum_comp (Fin.consEquiv X), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun i : Fin (n+1) =>
    g i (Fin.cons (α := X) x t i.castSucc) (t i))]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, Fin.castSucc_zero]
  ring

/-- The boundary factor and the rest of the path interact only at vertex zero. -/
lemma attach (f : X 0 → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hg : ∀ i x y, 0 ≤ g i x y)
    (h : ∀ y, (∑ u, w 0 u * f u) * (∑ u, w 0 u * g 0 u y) ≤
              ∑ u, w 0 u * (f u * g 0 u y)) :
    (∑ x, w 0 x * f x) * pathSum w g (fun _ => 1) ≤ pathSum w g f := by
  rw [cons, cons]
  unfold pathSum
  simp only [mul_one, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x t => w 0 x * f x * _)]
  refine Finset.sum_le_sum fun t _ => ?_
  let a := (∏ j : Fin (n+1), w j.succ (t j)) *
    ∏ i : Fin n, g i.succ (t i.castSucc) (t i.succ)
  have ha : 0 ≤ a := mul_nonneg (Finset.prod_nonneg fun _ _ => hw _ _)
    (Finset.prod_nonneg fun _ _ => hg _ _ _)
  have ht := mul_le_mul_of_nonneg_right (h (t 0)) ha
  simp only [Finset.mul_sum, Finset.sum_mul] at ht ⊢
  simpa only [a, mul_assoc, mul_left_comm, mul_comm] using ht

/-- Induct along a nonempty path, applying the two-factor inequality
    at the first shared vertex after the tail has been estimated. -/
theorem edges (hw : ∀ i x, 0 ≤ w i x) (hg : ∀ i x y, 0 ≤ g i x y)
    (hdep : ∀ i : Fin n, ∀ x y,
      (∑ u, w i.castSucc.succ u * g i.castSucc x u) *
        (∑ u, w i.castSucc.succ u * g i.succ u y) ≤
        ∑ u, w i.castSucc.succ u * (g i.castSucc x u * g i.succ u y)) :
    (∏ i : Fin (n+1), ∑ x, ∑ y, w i.castSucc x * w i.succ y * g i x y) ≤
      pathSum w g (fun _ => 1) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one, cons]
    simp only [nil, mul_one, Finset.mul_sum, mul_assoc]
    exact le_rfl
  | succ n ih =>
    let Y : Fin (n+2) → Type := fun j => X j.succ
    let v : ∀ i, Y i → ℝ := fun i => w i.succ
    let f : ∀ i : Fin (n+1), Y i.castSucc → Y i.succ → ℝ := fun i => g i.succ
    have hv : ∀ i x, 0 ≤ v i x := fun i => hw i.succ
    have hf : ∀ i x y, 0 ≤ f i x y := fun i => hg i.succ
    have htail := ih (X := Y) v f hv hf (fun i => hdep i.succ)
    rw [Fin.prod_univ_succ, cons]
    refine (mul_le_mul_of_nonneg_left htail ?_).trans ?_
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (hw _ _) (hw _ _)) (hg _ _ _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := attach (X := Y) v f (g 0 x) hv hf (hdep 0 x)
    simp only [mul_assoc, ← Finset.mul_sum, one_mul]
    exact mul_le_mul_of_nonneg_left h (hw 0 x)

end PathProduct

/-- Products of edge expectations are bounded by the expectation of their
    product when each pair of adjacent edges has nonnegative conditional
    covariance at its shared coordinate. -/
theorem harris_chain {h : ℕ} (X : Fin (h+1) → Type) [∀ j, Fintype (X j)]
    (w : ∀ j, X j → ℝ) (g : ∀ i : Fin h, X i.castSucc → X i.succ → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (_hw1 : ∀ i, ∑ x, w i x ≤ 1)
    (hg : ∀ i x y, 0 ≤ g i x y)
    (hdep : ∀ i j : Fin h, ∀ e : i.succ = j.castSucc, ∀ x y,
      (∑ u, w i.succ u * g i x u) * (∑ u, w i.succ u * g j (e ▸ u) y) ≤
        ∑ u, w i.succ u * (g i x u * g j (e ▸ u) y)) (hh : 1 ≤ h) :
    (∏ i : Fin h, ∑ x, ∑ y, w i.castSucc x * w i.succ y * g i x y) ≤
      ∑ t : (j : Fin (h+1)) → X j, (∏ j, w j (t j)) * ∏ i, g i (t i.castSucc) (t i.succ) := by
  cases h with
  | zero => omega
  | succ n =>
    simpa only [PathProduct.pathSum, one_mul] using
      PathProduct.edges w g hw hg (fun i => hdep i.castSucc i.succ rfl)

end Av1324C30aLB
