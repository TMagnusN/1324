module

public import Av1324C30aLB.Tilt.Swap

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

def mark (T : PlaneForest) : ℝ := if T = chain then 1 else 0

def slots (T : PlaneForest) : ℝ := ∑ i ∈ Finset.range T.size, mark (suffix T i)

lemma slots_cons (C T : PlaneForest) :
    slots (.node C :: T) = mark (.node C :: T) + slots C + slots T := by
  unfold slots
  rw [PlaneForest.size_cons,PNode.size_node,show 1+C.size+T.size=C.size+T.size+1 by omega,
    Finset.sum_range_succ',suffix_zero,Finset.sum_range_add]
  have a : (∑ i ∈ Finset.range C.size, mark (suffix (.node C :: T) (i+1))) =
      ∑ i ∈ Finset.range C.size, mark (suffix C i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [suffix,ite_eq_left (Finset.mem_range.mp hi)]
  have b : (∑ i ∈ Finset.range T.size, mark (suffix (.node C :: T) (C.size+i+1))) =
      ∑ i ∈ Finset.range T.size, mark (suffix T i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [suffix,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
  rw [a,b]
  ring

lemma slots_lower (T : PlaneForest) : mark T + countRightSib chain T ≤ slots T := by
  suffices ∀ n (F : PlaneForest), F.size ≤ n → mark F + countRightSib chain F ≤ slots F from
    this T.size T le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF
    cases F with
    | nil => simp [slots,mark,chain,countRightSib,sumRightSib]
    | cons x T =>
      cases x with
      | node C =>
        simp only [PlaneForest.size_cons,PNode.size_node] at hF
        have hc := ih (PlaneForest.size C) (by omega) C le_rfl
        have ht := ih (PlaneForest.size T) (by omega) T le_rfl
        have hmc : 0 ≤ mark C := by unfold mark; split <;> norm_num
        rw [slots_cons]
        change _ + (mark T + countRightSib chain C + countRightSib chain T) ≤ _
        linarith

lemma count_le_slots (T : PlaneForest) : countRightSib chain T ≤ slots T := by
  have h : 0 ≤ mark T := by unfold mark; split <;> norm_num
  linarith [slots_lower T]

end
end Av1324C30aLB.Tilt
