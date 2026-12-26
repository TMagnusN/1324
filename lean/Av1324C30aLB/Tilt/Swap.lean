module

public import Av1324C30aLB.Tilt.Gain

@[expose] public section
namespace Av1324C30aLB.Tilt

/-- The forest beginning at preorder position i, through the last sibling. -/
def suffix : PlaneForest → ℕ → PlaneForest
  | [], _ => []
  | .node C :: T, 0 => .node C :: T
  | .node C :: T, i+1 =>
    if i < (PlaneForest.size C) then suffix C i else suffix T (i - (PlaneForest.size C))

/-- Replace an entire sibling suffix, keeping its starting position. -/
def put (F : PlaneForest) : PlaneForest → ℕ → PlaneForest
  | [], _ => []
  | .node _ :: _, 0 => F
  | .node C :: T, i+1 =>
    if i < (PlaneForest.size C) then .node (put F C i) :: T else .node C :: put F T (i-(PlaneForest.size C))

/-- Remove the edge of a final two-vertex chain. -/
inductive Turn : ℕ → PlaneForest → PlaneForest → Prop
  | root : Turn 0 chain pair
  | inner {i C D} (T : PlaneForest) : Turn i C D → Turn (i+1) (.node C :: T) (.node D :: T)
  | outer {i T U} (C : PlaneForest) : Turn i T U → Turn (i + (PlaneForest.size C) + 1) (.node C :: T) (.node C :: U)

@[simp] lemma suffix_zero (T : PlaneForest) : suffix T 0 = T := by
  cases T with
  | nil => simp [suffix]
  | cons t _ => cases t; simp [suffix]

lemma suffix_size (T : PlaneForest) (i : ℕ) (h : i < T.size) :
    i + (suffix T i).size ≤ T.size := by
  induction T, i using suffix.induct with
  | case1 => simp at h
  | case2 => simp
  | case3 C T i hc ih =>
    rw [suffix, ite_eq_left hc]
    simp only [PlaneForest.size_cons,PNode.size_node] at *
    have := ih hc
    omega
  | case4 C T i hc ih =>
    rw [suffix, ite_eq_right hc]
    simp only [PlaneForest.size_cons,PNode.size_node] at *
    have := ih (by omega)
    omega

lemma suffix_empty (T : PlaneForest) (i : ℕ) (h : T.size ≤ i) : suffix T i = [] := by
  induction T, i using suffix.induct with
  | case1 => simp [suffix]
  | case2 => simp at h
  | case3 C T i hc ih => simp only [PlaneForest.size_cons,PNode.size_node] at h; omega
  | case4 C T i hc ih =>
    simp only [PlaneForest.size_cons,PNode.size_node] at h
    rw [suffix, ite_eq_right hc]
    exact ih (by omega)

lemma suffix_lt {T F : PlaneForest} {i : ℕ} (h : suffix T i = F) (hf : F ≠ []) :
    i < T.size := by
  by_contra! hx
  exact hf (h.symm.trans (suffix_empty _ _ hx))

lemma Turn.size {i T U} (h : Turn i T U) : U.size = T.size := by
  induction h with
  | root => rfl
  | inner _ _ ih | outer _ _ ih => simp [ih]

lemma Turn.bounds {i T U} (h : Turn i T U) : i + 2 ≤ T.size := by
  induction h with
  | root => exact le_rfl
  | inner _ _ ih | outer _ _ ih => simp only [PlaneForest.size_cons,PNode.size_node]; omega

lemma turn_of_chain {T : PlaneForest} {i : ℕ} (h : suffix T i = chain) :
    Turn i T (put pair T i) := by
  induction T, i using suffix.induct with
  | case1 => rw [suffix] at h; contradiction
  | case2 C T =>
    rw [suffix_zero] at h
    rw [put,h]
    exact .root
  | case3 C T i hc ih =>
    simp only [suffix, put, hc, ↓reduceIte] at *
    exact .inner T (ih h)
  | case4 C T i hc ih =>
    simp only [suffix, put, hc, ↓reduceIte] at h ⊢
    simpa only [Nat.sub_add_cancel (not_lt.mp hc)] using Turn.outer C (ih h)

lemma turn_of_pair {T : PlaneForest} {i : ℕ} (h : suffix T i = pair) :
    Turn i (put chain T i) T := by
  induction T, i using suffix.induct with
  | case1 => rw [suffix] at h; contradiction
  | case2 C T =>
    rw [suffix_zero] at h
    rw [put,h]
    exact .root
  | case3 C T i hc ih =>
    simp only [suffix, put, hc, ↓reduceIte] at *
    exact .inner T (ih h)
  | case4 C T i hc ih =>
    simp only [suffix, put, hc, ↓reduceIte] at h ⊢
    simpa only [Nat.sub_add_cancel (not_lt.mp hc)] using Turn.outer C (ih h)

lemma Turn.targets {i T U} (h : Turn i T U) :
    suffix T i = chain ∧ suffix U i = pair ∧ put pair T i = U ∧ put chain U i = T := by
  induction h with
  | root => simp [chain, pair, leaf, put]
  | inner T h ih =>
    rcases ih with ⟨a,b,c,d⟩
    have hi := h.bounds
    rw [suffix, suffix, put, put]
    simp only [h.size, show _ < _ from Nat.lt_of_succ_le (Nat.le_trans (Nat.le_succ _) hi),
      ↓reduceIte, a, b, c, d, and_self]
  | outer C h ih =>
    rcases ih with ⟨a,b,c,d⟩
    rw [suffix, suffix, put, put]
    simp only [not_lt.mpr (Nat.le_add_left _ _), ↓reduceIte, Nat.add_sub_cancel, a, b, c, d, and_self]

lemma Turn.other {i T U} (h : Turn i T U) (j : ℕ) (hne : j ≠ i) :
    suffix T j = suffix U j ∨ (2 < (suffix T j).size ∧ 2 < (suffix U j).size) := by
  induction h generalizing j with
  | root =>
    left
    by_cases hx : 2 ≤ j
    · rw [suffix_empty _ _ hx, suffix_empty _ _ hx]
    · obtain rfl : j = 1 := by omega
      simp [suffix, chain, pair, leaf]
  | inner T h ih =>
    cases j with
    | zero =>
      right
      have hi := h.bounds
      simp only [suffix_zero,PlaneForest.size_cons,PNode.size_node,h.size]
      omega
    | succ j =>
      rw [suffix,suffix,h.size]
      split
      · exact ih _ (by omega)
      · exact .inl rfl
  | outer C h ih =>
    cases j with
    | zero =>
      right
      have hi := h.bounds
      simp only [suffix_zero,PlaneForest.size_cons,PNode.size_node,h.size]
      omega
    | succ j =>
      rw [suffix,suffix]
      split
      · exact .inl rfl
      · exact ih _ (by omega)

lemma Turn.suffix_iff {i T U} (h : Turn i T U) {j : ℕ} (hne : j ≠ i)
    (F : PlaneForest) (hf : F.size = 2) : suffix T j = F ↔ suffix U j = F := by
  rcases h.other j hne with e | ⟨a,b⟩
  · rw [e]
  · constructor <;> intro e
    · rw [e,hf] at a; omega
    · rw [e,hf] at b; omega

end Av1324C30aLB.Tilt
