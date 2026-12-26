module

public import StackBound.Moment
public import StackBound.SparseCore

@[expose] public section
namespace StackBound
open Finset
namespace Machine

lemma gather_ge (f : ℕ × ℕ → ℕ) (xs : List (ℕ × ℕ)) :
    ∑ e ∈ xs.toFinset, f e ≤ gather f xs := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    rw [List.toFinset_cons,gather]
    by_cases h : x ∈ xs.toFinset
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      exact Nat.add_le_add_left ih _

variable {M : Machine} {E : Routes} {b : Bool}

lemma le_sparse (h : M.routed E b) (p : Potential) (s i j : ℕ) :
    M.total p b s i j ≤ M.sparse E p b s i j := by
  simp only [routed,List.all_eq_true,List.mem_range,List.contains_iff_mem] at h
  unfold sparse
  refine le_trans ?_ (gather_ge _ _)
  let A := (range (M.cap+1) ×ˢ range (M.size b)).filter
    (fun e => M.push b e.1 e.2 = if b then i else j)
  have sub : A ⊆ (E b (if b then i else j)).toFinset := by
    rintro ⟨d,k⟩ he
    obtain ⟨ha,eq⟩ := mem_filter.mp he
    obtain ⟨hd,hk⟩ := mem_product.mp ha
    rw [List.mem_toFinset,← eq]
    exact h d (mem_range.mp hd) k (mem_range.mp hk)
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  unfold total A
  rw [accum_sum,sum_filter,sum_product]
  refine sum_le_sum fun d _ => ?_
  by_cases ht : M.move b s d < M.states
  · simp only [part,ht,ite_true,accum_sum,mul_sum,contribution,mul_ite,mul_zero]
    exact le_rfl
  · simp [part,ht]

lemma check_of_sparse (hB : M.routed E true) (hR : M.routed E false)
    {p : Potential} {num div s i j : ℕ} (h : M.testRow E p num div s i j) :
    M.row p num div s i j := by
  simp only [testRow,row,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  have ha := Nat.mul_le_mul_left div (le_sparse hB p s i j)
  have hb := Nat.mul_le_mul_left div (le_sparse hR p s i j)
  have hs := Nat.add_le_add ha hb
  refine ⟨⟨h.1.1,lt_of_le_of_lt hs h.1.2⟩,?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
    (lt_of_lt_of_le h.2 (Nat.pow_le_pow_left (Nat.sub_le_sub_left hs _) _))

lemma verified_of_sparse (hm : M.valid) (hB : M.routed E true) (hR : M.routed E false)
    {p : Potential} {num div : ℕ} (hn : 0 < num) (hd : 0 < div)
    (h : (List.range M.states).all (M.sparseState E p num div)) : Verified M p num div := by
  refine ⟨hm,hn,hd,?_⟩
  simp only [checkState,sparseState,List.all_eq_true] at h ⊢
  exact fun s hs i hi j hj => check_of_sparse hB hR (h s hs i hi j hj)

end Machine
end StackBound
