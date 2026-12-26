module

public import Av1324C30aLB.TripleDual
public import Av1324C30aLB.SiblingRates

@[expose] public section

namespace Av1324C30aLB
open SiblingFlow

lemma IsLeafThirdAdd.mirror {S T : PlaneForest} (h : IsLeafThirdAdd S T) :
    IsLeafThirdAdd S.mirror T.mirror := by
  induction h with
  | sib A B =>
    simpa [PlaneForest.mirror_append, PlaneForest.mirror, PNode.mirror, List.append_assoc] using
      IsLeafThirdAdd.sib B.mirror A.mirror
  | inside A B C Cp _ ih =>
    simpa [PlaneForest.mirror_append, PlaneForest.mirror, PNode.mirror, List.append_assoc] using
      IsLeafThirdAdd.inside B.mirror A.mirror C.mirror Cp.mirror ih

namespace Triple

theorem insertion {F D t θ : ℝ} {u v : Prices} {n : ℕ}
    (hu : ∀ b k, 0 ≤ u b k) (hv : ∀ b k, 0 ≤ v b k)
    (hc : Triple.Covers u v n F D t θ) :
    InsertionBound IsLeafThirdAdd F D t θ := by
  intro z μ δ G S T h hz hμ hδ ht hden htop h0 h1 hne hf hd hF hD hθ0 hθ
  obtain ⟨A, i, hi, hi₂, _⟩ := Twin.third_embeddings h
  exact Triple.bound hi hi₂ hz hμ hδ ht hden htop h0 h1 hne hf hd hF hD hθ0 hθ hu hv hc

noncomputable def weightedOuter : Prices := fun h k =>
  if h then 0 else (([13678827, 38601940, 69997916, 108838181, 153830209, 183048288].getD k 0 : ℕ) : ℝ) / 100000000

noncomputable def weightedInner : Prices := fun h k =>
  (((if h then [35268996, 89210486, 167619268, 273733071, 392149735, 421367814]
    else [22166057, 58463634, 108058769, 172894170, 246956882, 276174962]).getD k 0 : ℕ) : ℝ) / 100000000

lemma weighted_nn (h : Bool) (k : ℕ) : 0 ≤ weightedOuter h k ∧ 0 ≤ weightedInner h k := by
  unfold weightedOuter weightedInner
  split <;> exact ⟨by positivity, by positivity⟩

lemma weighted_covers :
    Triple.Covers weightedOuter weightedInner 6 (113582831 / 100000000) (233471 / 100000000) (1315773 / 12500000) (15133551 / 12500000) := by
  intro a b j
  cases a <;> cases b <;> fin_cases j <;>
    norm_num [weightedInner, weightedOuter, charge, pay, source, target, part, gain, debit, credit,
      Finset.sum_range_succ, List.getD]

end Triple

/-- Two adjacent leaf siblings allow a third at the larger rate 1.21068408. -/
theorem prop_sibling_third {z θthird : ℝ}
    (hz : 25 / 269 ≤ z) (hz8 : 8 * z < 1)
    (hθ : θthird ≤ 15133551 / 12500000) :
    (∀ S₁ S Sp, IsLeafThirdAdd S Sp → θthird * H z S₁ S ≤ H z S₁ Sp) ∧
    (∀ S Sp S₂, IsLeafThirdAdd S Sp → θthird * H z S S₂ ≤ H z Sp S₂) := by
  have tracked : InsertionBound IsLeafThirdAdd (113582831 / 100000000) (233471 / 100000000) (1315773 / 12500000) (15133551 / 12500000) :=
    Triple.insertion (fun a k => (Triple.weighted_nn a k).1)
    (fun a k => (Triple.weighted_nn a k).2) Triple.weighted_covers
  have h := prop_of_insertion (μ := 113081613 / 100000000) (δ := 1513319 / 100000000)
    (u := 11936923 / 100000000) (L := IsLeafThirdAdd) (F := 113582831 / 100000000) (D := 233471 / 100000000)
    (t := 1315773 / 12500000) (θ := 15133551 / 12500000) IsLeafThirdAdd.mirror
    (by norm_num) hz hz8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) @tracked
  constructor
  · intro S₁ S Sp hs
    exact (mul_le_mul_of_nonneg_right hθ (H_nonneg z S₁ S)).trans (h.1 S₁ S Sp hs)
  · intro S Sp S₂ hs
    exact (mul_le_mul_of_nonneg_right hθ (H_nonneg z S S₂)).trans (h.2 S Sp S₂ hs)

end Av1324C30aLB
