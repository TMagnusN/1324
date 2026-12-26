module

public import Av1324C30aLB.Tilt.Swap
public import Av1324C30aLB.Staircase
public import Av1324C30aLB.SpineMaps

@[expose] public section
namespace Av1324C30aLB.Tilt

def anc (T : PlaneForest) (i j : ℕ) : Prop :=
  isProperAnc ((prePaths T)[i]!) ((prePaths T)[j]!) = true

lemma anc_cons (C T : PlaneForest) {i j : ℕ} (hlt : i < j) (hj : j < 1+C.size+T.size) :
    anc (.node C :: T) i j ↔
      if j < 1+C.size then i=0 ∨ anc C (i-1) (j-1)
      else if i < 1+C.size then False else anc T (i-(1+C.size)) (j-(1+C.size)) := by
  have pre : prePaths (.node C :: T) =
      prePaths (PlaneForest.appendNode [] C) ++ prePathsForest 1 T := by
    simp only [PlaneForest.appendNode, List.nil_append, prePaths,prePathsForest,
      List.append_nil]
  let R := PlaneForest.appendNode [] C
  have rs : R.size = 1+C.size := by simp [R, PlaneForest.size_appendNode]
  have ls : (prePaths R).length = 1+C.size := by rw [length_prePaths,rs]
  have lr := length_prePathsForest 1 T
  have left : ∀ k < 1+C.size, (prePaths (.node C :: T))[k]! = (prePaths R)[k]! := by
    intro k hk
    rw [pre]
    exact getElem!_append_left_of_lt _ _ _ (by rw [ls]; exact hk)
  have right : ∀ k, 1+C.size ≤ k → k < 1+C.size+T.size →
      (prePaths (.node C :: T))[k]! = (prePathsForest 1 T)[k-(1+C.size)]! := by
    intro k hk hg
    rw [pre,getElem!_append_right_of_le _ _ k (by rw [ls]; exact hk)
      (by rw [ls,lr]; exact hg),ls]
  unfold anc
  split
  next hj' =>
    rw [left i (by omega), left j hj']
    have h := prePaths_appendNode_anc [] C i j (by rw [rs]; omega) (by rw [rs]; omega)
    by_cases hi : i=0
    · exact iff_of_true (h.2.2.1 hi (by simpa only [PlaneForest.size_nil,← hi] using hlt)) (.inl hi)
    · have g := h.2.2.2 (by simp; omega) (by simp; omega)
      simp only [PlaneForest.size_nil, Nat.sub_zero] at g
      rw [g,or_iff_right hi]
  next hj' =>
    rw [right j (by omega) hj]
    split
    next hi =>
      rw [left i hi]
      rcases prePaths_getElem!_head_lt R (j:=i) (by rw [rs]; omega) with ⟨a,ax,ea,ha⟩
      rcases prePathsForest_getElem!_head_lt 1 T (j:=j-(1+C.size)) (by omega) with
        ⟨b,bx,eb,hb,_⟩
      have hr : R.length = 1 := rfl
      rw [ea,eb,isProperAnc_false_of_head_ne (by omega : a ≠ b)]
      simp
    next hi =>
      rw [right i (by omega) (by omega),prePathsForest_anc_eq 1 T (by omega) (by omega)]

lemma Turn.ancestor {k T U} (h : Turn k T U) {i j : ℕ} (hlt : i < j) (hj : j < T.size) :
    anc T i j ↔ anc U i j ∨ (i=k ∧ j=k+1) := by
  induction h generalizing i j with
  | root =>
    change j < 2 at hj
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    exact iff_of_true (by unfold anc; decide +kernel) (.inr ⟨rfl,rfl⟩)
  | @inner k C D T h ih =>
    change j < 1+C.size+T.size at hj
    rw [anc_cons C T hlt hj, anc_cons D T hlt (by rw [h.size]; exact hj),h.size]
    have := h.bounds
    split
    · by_cases hi : i=0
      · simp [hi]
      rw [or_iff_right hi, or_iff_right hi, ih (by omega) (by omega)]
      have e : i-1=k ∧ j-1=k+1 ↔ i=k+1 ∧ j=k+1+1 := by omega
      rw [e]
    · rw [or_iff_left (by omega)]
  | @outer k T U C h ih =>
    change j < 1+C.size+T.size at hj
    rw [anc_cons C T hlt hj, anc_cons C U hlt (by rw [h.size]; exact hj)]
    split
    · rw [or_iff_left (by omega : ¬(i=k+C.size+1 ∧ j=k+C.size+1+1))]
    split
    · rw [or_iff_left (by omega)]
    rw [ih (by omega) (by omega)]
    have e : i-(1+C.size)=k ∧ j-(1+C.size)=k+1 ↔
      i=k+C.size+1 ∧ j=k+C.size+1+1 := by omega
    rw [e]

/-- The only extra restriction when a pair of adjacent leaves becomes a chain. -/
def Free (V : PlaneForest) (w : List Bool) (i : ℕ) : Prop :=
  ∀ a b c d : Fin w.length, a < b → b < c → c < d →
    w[a] = false → w[b] = true → w[c] = false → w[d] = true →
    isProperAnc ((postPaths V)[(w.take c.val).count false]!)
      ((postPaths V)[(w.take a.val).count false]!) = true →
    (w.take b.val).count true = i → (w.take d.val).count true ≠ i+1

theorem Turn.admissible {i T U} (h : Turn i T U) (V : PlaneForest) (w : List Bool) :
    Admissible T V w ↔ Admissible U V w ∧ Free V w i := by
  constructor
  · intro h0
    refine ⟨⟨h0.1.trans h.size.symm,h0.2.1,?_⟩,?_⟩
    · intro a b c d ab bc cd ha hb hc hd hx
      have j := count_take_lt_of_lt true w (lt_trans bc cd) d.isLt hb
      have k := count_take_lt_of_getElem true w d.val d.isLt hd
      rw [h0.1] at k
      exact h0.2.2 a b c d ab bc cd ha hb hc hd ⟨hx.1,(h.ancestor j k).mpr (.inl hx.2)⟩
    · intro a b c d ab bc cd ha hb hc hd hx hv hw
      have j := count_take_lt_of_lt true w (lt_trans bc cd) d.isLt hb
      have k := count_take_lt_of_getElem true w d.val d.isLt hd
      rw [h0.1] at k
      exact h0.2.2 a b c d ab bc cd ha hb hc hd ⟨hx,(h.ancestor j k).mpr (.inr ⟨hv,hw⟩)⟩
  · rintro ⟨h0,h1⟩
    refine ⟨h0.1.trans h.size,h0.2.1,?_⟩
    intro a b c d ab bc cd ha hb hc hd hx
    have j := count_take_lt_of_lt true w (lt_trans bc cd) d.isLt hb
    have k := count_take_lt_of_getElem true w d.val d.isLt hd
    rw [h0.1,h.size] at k
    rcases (h.ancestor j k).mp hx.2 with eq | ⟨hv,hw⟩
    · exact h0.2.2 a b c d ab bc cd ha hb hc hd ⟨hx.1,eq⟩
    · exact h1 a b c d ab bc cd ha hb hc hd hx.1 hv hw

end Av1324C30aLB.Tilt
