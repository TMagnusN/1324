-- Adapted in part from G. Du (2026), c30a-stanley-wilf-constant,
-- 4252e532c3b7e68a44d83e863c1b9caf77ea06ec, under Apache-2.0.
-- This file strengthens the second leaf transfer by keeping the left sibling.
module

public import Av1324C30aLB.RightSpine

/-!
# A sibling correction to the second leaf transfer

At a cut immediately after a leaf, an attached nonempty forest begins with a
sibling insertion.  Build the new sibling before filling in the children of
either root.  The extra weight survives summation over all admissible words.
-/

@[expose] public section

namespace Av1324C30aLB

namespace SiblingFull

variable {G : PlaneForest → ENNReal} {μ γ : ENNReal}

private lemma insert_after_leaf
    (h0 : ∀ U Up, IsLeafAdd U Up → μ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * G U ≤ G Up)
    (A L R : PlaneForest) :
    bfsForestTailWeight μ γ A * G (L ++ [PNode.node []] ++ R) ≤
      G (L ++ [PNode.node []] ++ A ++ R) := by
  induction A generalizing L with
  | nil => simp [bfsForestTailWeight]
  | cons t ts ih =>
    cases t with
    | node C =>
      have first := h1 _ _ (IsLeafSiblingAdd.sib L R)
      have rest : bfsForestTailWeight μ γ ts * G (L ++ [PNode.node [], PNode.node []] ++ R) ≤
          G (L ++ [PNode.node [], PNode.node []] ++ ts ++ R) := by
        simpa [List.append_assoc] using ih (L ++ [PNode.node []])
      let J : PlaneForest → ENNReal :=
        fun X => G (L ++ [PNode.node [], PNode.node X] ++ ts ++ R)
      have j0 : ∀ U Up, IsLeafAdd U Up → μ * J U ≤ J Up := by
        intro U Up h
        exact h0 _ _ (by simpa [List.append_assoc] using
          IsLeafAdd.inside (L ++ [PNode.node []]) (ts ++ R) U Up h)
      have j1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * J U ≤ J Up := by
        intro U Up h
        exact h1 _ _ (by simpa [List.append_assoc] using
          IsLeafSiblingAdd.inside (L ++ [PNode.node []]) (ts ++ R) U Up h)
      have fill : bfsForestWeight μ γ C * J [] ≤ J C := by
        simpa using G_insert_forest_ge (PlaneForest.size C) J j0 j1 C [] [] (le_refl _)
      rw [bfsForestTailWeight, bfsTreeWeight]
      calc
        _ = bfsForestWeight μ γ C * (bfsForestTailWeight μ γ ts *
            (γ * μ * G (L ++ [PNode.node []] ++ R))) := by ring
        _ ≤ bfsForestWeight μ γ C * (bfsForestTailWeight μ γ ts *
            G (L ++ [PNode.node [], PNode.node []] ++ R)) := by gcongr
        _ ≤ bfsForestWeight μ γ C * J [] := by
          exact mul_le_mul_of_nonneg_left rest zero_le
        _ ≤ J C := fill
        _ = _ := by simp [J, List.append_assoc]

private lemma right_spine_zero (C : PlaneForest) (h : rightSpineEnd C = 0) : C = [] := by
  induction C with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => cases u; simp [rightSpineEnd, rightSpineNode] at h
    | cons t ts =>
      simp only [rightSpineEnd] at h
      exact False.elim (List.cons_ne_nil _ _ (ih h))

private lemma attach_after_leaf
    (h0 : ∀ U Up, IsLeafAdd U Up → μ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * G U ≤ G Up)
    (U : PlaneForest) (k : ℕ) (hk : k ≤ U.size) (hc : cutSpineLen U k = 1)
    (A B : PlaneForest) :
    bfsForestTailWeight μ γ A * bfsForestWeight μ γ B * G U ≤
      G (attachAtCut U k [A, B]) := by
  induction hn : U.size using Nat.strong_induction_on generalizing U k G with
  | ind n ih =>
    match U, k with
    | _, 0 => simp [cutSpineLen, cutSpinePreIdxs] at hc
    | [], _ + 1 => simp at hk
    | PNode.node C :: ts, k + 1 =>
      simp only [PlaneForest.size_cons, PNode.size_node] at hn hk
      rw [attachAtCut.eq_def]
      dsimp only
      split_ifs with hlt heq
      · rw [cutSpineLen_cons_lt C ts hlt] at hc
        let J : PlaneForest → ENNReal := fun X => G (PNode.node X :: ts)
        have j0 : ∀ U Up, IsLeafAdd U Up → μ * J U ≤ J Up :=
          fun U Up h => h0 _ _ (by simpa using IsLeafAdd.inside [] ts U Up h)
        have j1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * J U ≤ J Up :=
          fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.inside [] ts U Up h)
        exact ih (PlaneForest.size C) (by omega) (G := J) j0 j1 C k (by omega) hc rfl
      · rw [cutSpineLen_cons_eq C ts heq] at hc
        have hnil := right_spine_zero C (by omega)
        subst C
        let J : PlaneForest → ENNReal := fun X => G (PNode.node X :: (A ++ ts))
        have j0 : ∀ U Up, IsLeafAdd U Up → μ * J U ≤ J Up :=
          fun U Up h => h0 _ _ (by simpa using IsLeafAdd.inside [] (A ++ ts) U Up h)
        have j1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * J U ≤ J Up :=
          fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.inside [] (A ++ ts) U Up h)
        have ha : bfsForestTailWeight μ γ A * G (PNode.node [] :: ts) ≤ J [] := by
          simpa [J] using insert_after_leaf h0 h1 A [] ts
        have hb : bfsForestWeight μ γ B * J [] ≤ J B := by
          simpa using G_insert_forest_ge B.size J j0 j1 B [] [] (le_refl _)
        rw [mul_comm (bfsForestTailWeight _ _ _), mul_assoc]
        exact (mul_le_mul_of_nonneg_left ha zero_le).trans hb
      · rw [cutSpineLen_cons_gt C ts (by omega)] at hc
        let J : PlaneForest → ENNReal := fun X => G (PNode.node C :: X)
        have j0 : ∀ U Up, IsLeafAdd U Up → μ * J U ≤ J Up :=
          fun U Up h => h0 _ _ (by simpa using IsLeafAdd.append_left [PNode.node C] h)
        have j1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * J U ≤ J Up :=
          fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.append_left [PNode.node C] h)
        exact ih (PlaneForest.size ts) (by omega) (G := J) j0 j1 ts (k - PlaneForest.size C) (by omega) hc rfl


private lemma cut_eq_end (U : PlaneForest) : cutSpineLen U U.size = rightSpineEnd U := by
  induction U with
  | nil => simp [cutSpineLen, cutSpinePreIdxs, rightSpineEnd]
  | cons x xs ih =>
    cases x with
    | node C =>
      cases xs with
      | nil =>
        simp only [PlaneForest.size_cons, PlaneForest.size_nil, Nat.add_zero, PNode.size_node,
          rightSpineEnd, rightSpineNode, Nat.add_comm 1]
        simpa only [Nat.add_comm 1] using cutSpineLen_cons_eq C [] rfl
      | cons x xs =>
        have : 1 ≤ x.size := by cases x; simp
        have hp : 0 < PlaneForest.size (x :: xs) := by simp only [PlaneForest.size_cons]; omega
        rw [show PlaneForest.size (PNode.node C :: x :: xs) =
            PlaneForest.size C + PlaneForest.size (x :: xs) + 1 by
          simp only [PlaneForest.size_cons, PNode.size_node]; omega]
        rw [cutSpineLen_cons_gt C _ (by omega), Nat.add_sub_cancel_left]
        exact ih

private lemma attach_eq_end (U : PlaneForest) (As : List PlaneForest) :
    attachAtCut U U.size As = attachRightEnd U As := by
  cases As with
  | nil =>
    simpa [attachRightEnd] using attachAtCut_replicate_nil U U.size 0
  | cons A As =>
    induction U with
    | nil => simp [attachAtCut, attachRightEnd]
    | cons x xs ih =>
      cases x with
      | node C =>
        cases xs with
        | nil =>
          cases As <;> simp [PNode.size_node, Nat.add_comm 1, attachAtCut, attachRightEnd, attachRightNode]
        | cons x xs =>
          have : 1 ≤ x.size := by cases x; simp
          have hp : 0 < PlaneForest.size (x :: xs) := by simp only [PlaneForest.size_cons]; omega
          rw [show PlaneForest.size (PNode.node C :: x :: xs) =
              PlaneForest.size C + PlaneForest.size (x :: xs) + 1 by
            simp only [PlaneForest.size_cons, PNode.size_node]; omega]
          rw [attachAtCut.eq_def, attachRightEnd.eq_def]
          dsimp only
          simp only [show ¬ PlaneForest.size C + PlaneForest.size (x :: xs) < PlaneForest.size C by omega,
            show ¬ PlaneForest.size C + PlaneForest.size (x :: xs) = PlaneForest.size C by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, ih]

/-- The penultimate attachment is the list of right siblings of the
previous leaf. Its children occupy the final attachment. -/
private noncomputable def spineWeight (μ γ : ENNReal) : List PlaneForest → ENNReal
  | [] => 1
  | [A] => bfsForestWeight μ γ A
  | [A, B] => bfsForestTailWeight μ γ A * bfsForestWeight μ γ B
  | A :: B :: C :: rest => bfsForestWeight μ γ A * spineWeight μ γ (B :: C :: rest)

private lemma spineWeight_cons (μ γ : ENNReal) (A : PlaneForest) {As : List PlaneForest}
    (h : 2 ≤ As.length) :
    spineWeight μ γ (A :: As) = bfsForestWeight μ γ A * spineWeight μ γ As := by
  match As with
  | [] => simp at h
  | [_] => simp at h
  | _ :: _ :: _ => rw [spineWeight]

private lemma spine_attach
    (h0 : ∀ U Up, IsLeafAdd U Up → μ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * G U ≤ G Up)
    (U : PlaneForest) (k : ℕ) (hk : k ≤ U.size)
    (As : List PlaneForest) (hlen : As.length = cutSpineLen U k + 1)
    (hp : 0 < cutSpineLen U k) :
    spineWeight μ γ As * G U ≤ G (attachAtCut U k As) := by
  induction hn : U.size using Nat.strong_induction_on generalizing U k G As with
  | ind n ih =>
    by_cases hc : cutSpineLen U k = 1
    · obtain ⟨A, B, rfl⟩ := List.length_eq_two.mp (show As.length = 2 by omega)
      exact attach_after_leaf h0 h1 U k hk hc A B
    match U, k with
    | _, 0 => simp [cutSpineLen, cutSpinePreIdxs] at hp
    | [], _ + 1 => simp at hk
    | PNode.node C :: ts, k + 1 =>
      simp only [PlaneForest.size_cons, PNode.size_node] at hn hk
      rw [attachAtCut.eq_def]
      dsimp only
      split_ifs with hlt heq
      · rw [cutSpineLen_cons_lt C ts hlt] at hlen hp
        let J : PlaneForest → ENNReal := fun X => G (PNode.node X :: ts)
        have j0 : ∀ U Up, IsLeafAdd U Up → μ * J U ≤ J Up :=
          fun U Up h => h0 _ _ (by simpa using IsLeafAdd.inside [] ts U Up h)
        have j1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * J U ≤ J Up :=
          fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.inside [] ts U Up h)
        exact ih (PlaneForest.size C) (by omega) (G := J) j0 j1 C k (by omega) As hlen hp rfl
      · rw [cutSpineLen_cons_eq C ts heq] at hc hlen
        cases As with
        | nil => simp at hlen
        | cons A As =>
          simp only [List.length_cons] at hlen
          let J : PlaneForest → ENNReal := fun X => G (PNode.node X :: ts)
          have j0 : ∀ U Up, IsLeafAdd U Up → μ * J U ≤ J Up :=
            fun U Up h => h0 _ _ (by simpa using IsLeafAdd.inside [] ts U Up h)
          have j1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * J U ≤ J Up :=
            fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.inside [] ts U Up h)
          have hinner := ih (PlaneForest.size C) (by omega) (G := J) j0 j1 C
            (PlaneForest.size C) (le_refl _) As
            (by rw [cut_eq_end]; omega) (by rw [cut_eq_end]; omega) rfl
          rw [attach_eq_end] at hinner
          let u := PNode.node (attachRightEnd C As)
          have houter : bfsForestWeight μ γ A * G (u :: ts) ≤ G (u :: (A ++ ts)) := by
            simpa using G_insert_forest_ge A.size G h0 h1 A [u] ts (le_refl _)
          rw [spineWeight_cons μ γ A (by omega : 2 ≤ As.length), mul_assoc]
          exact (mul_le_mul_of_nonneg_left hinner zero_le).trans houter
      · rw [cutSpineLen_cons_gt C ts (by omega)] at hlen hp
        let J : PlaneForest → ENNReal := fun X => G (PNode.node C :: X)
        have j0 : ∀ U Up, IsLeafAdd U Up → μ * J U ≤ J Up :=
          fun U Up h => h0 _ _ (by simpa using IsLeafAdd.append_left [PNode.node C] h)
        have j1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * J U ≤ J Up :=
          fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.append_left [PNode.node C] h)
        exact ih (PlaneForest.size ts) (by omega) (G := J) j0 j1 ts
          (k - PlaneForest.size C) (by omega) As hlen hp rfl


private lemma scale_ordinary (z μ γ : ENNReal) (A : PlaneForest) :
    z ^ A.size * bfsForestWeight μ γ A = bfsForestWeight (z * μ) γ A := by
  simpa [totalSize, listBfsWeight] using listBfsWeight_mul_pow z μ γ [A]

private lemma scale_tail (z μ γ : ENNReal) (A : PlaneForest) :
    z ^ A.size * bfsForestTailWeight μ γ A = bfsForestTailWeight (z * μ) γ A := by
  cases A with
  | nil => simp [bfsForestTailWeight]
  | cons a as' =>
    simp only [show ∀ t : ENNReal,
        bfsForestTailWeight t γ (a :: as') = γ * bfsForestWeight t γ (a :: as') from
        fun t => by simp [bfsForestTailWeight, bfsForestWeight, mul_assoc]]
    rw [mul_left_comm, scale_ordinary]

noncomputable def attached (z : ENNReal) (G : PlaneForest → ENNReal)
    (U : PlaneForest) (k : ℕ) (As : List PlaneForest) : ENNReal :=
  let V := attachAtCut U k As
  z ^ V.size * G V

noncomputable def bonus (t γ δ : ENNReal) :=
  δ * (bfsTreeSum t γ * bfsTailSum t γ) * bfsForestSum t γ


private lemma scale_spine (z μ γ : ENNReal) (As : List PlaneForest) :
    z ^ totalSize As * spineWeight μ γ As = spineWeight (z * μ) γ As := by
  induction As with
  | nil => simp [totalSize, spineWeight]
  | cons A As ih =>
    match As with
    | [] => simpa [totalSize, spineWeight] using scale_ordinary z μ γ A
    | [B] =>
      simp only [spineWeight, totalSize, add_zero, pow_add]
      rw [mul_mul_mul_comm, scale_tail, scale_ordinary]
    | B :: C :: rest =>
      rw [spineWeight_cons μ γ A (by simp), spineWeight_cons (z * μ) γ A (by simp),
        totalSize_cons, pow_add, mul_mul_mul_comm, scale_ordinary, ih]

private lemma sum_spine (t γ : ENNReal) (r : ℕ) :
    bfsTailSum t γ * bfsForestSum t γ * bfsForestSum t γ ^ r ≤
      ∑' As : { As : List PlaneForest // As.length = r + 2 }, spineWeight t γ As.1 := by
  induction r with
  | zero =>
    let f : PlaneForest × PlaneForest → { As : List PlaneForest // As.length = 0 + 2 } :=
      fun x => ⟨[x.1, x.2], rfl⟩
    have hinj : Function.Injective f := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simpa [f] using h
    let g : PlaneForest × PlaneForest → ENNReal :=
      fun x => bfsForestTailWeight t γ x.1 * bfsForestWeight t γ x.2
    have hsum : (∑' x, g x) = bfsTailSum t γ * bfsForestSum t γ := by
      unfold g
      rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      rfl
    rw [pow_zero, mul_one, ← hsum]
    exact tsum_le_tsum_of_inj f hinj g _ (fun _ => le_refl _)
  | succ r ih =>
    let D := PlaneForest × { As : List PlaneForest // As.length = r + 2 }
    let f : D → { As : List PlaneForest // As.length = r.succ + 2 } :=
      fun x => ⟨x.1 :: x.2.1, by simp [x.2.2]⟩
    have hinj : Function.Injective f := by
      rintro ⟨a, ⟨as', ha⟩⟩ ⟨b, ⟨bs, hb⟩⟩ h
      simp only [f, Subtype.mk.injEq, List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    let g : D → ENNReal := fun x => bfsForestWeight t γ x.1 * spineWeight t γ x.2.1
    have hsum : (∑' x, g x) = bfsForestSum t γ *
        ∑' As : { As : List PlaneForest // As.length = r + 2 }, spineWeight t γ As.1 := by
      unfold g
      rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      rfl
    rw [pow_succ, ← mul_assoc, mul_comm _ (bfsForestSum t γ)]
    refine (mul_le_mul_of_nonneg_left ih zero_le).trans ?_
    rw [← hsum]
    refine tsum_le_tsum_of_inj f hinj g _ ?_
    rintro ⟨A, ⟨As, hA⟩⟩
    exact (spineWeight_cons t γ A (by omega : 2 ≤ As.length)).ge

private lemma full_cut_sum {δ : ENNReal} (hγ : γ = 1 + δ)
    (h0 : ∀ U Up, IsLeafAdd U Up → μ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * G U ≤ G Up)
    (z : ENNReal) (U : PlaneForest) (k r : ℕ) (hk : k ≤ U.size)
    (hc : cutSpineLen U k = r + 1) :
    (bfsForestSum (z * μ) γ ^ (r+2) + bonus (z * μ) γ δ * bfsForestSum (z * μ) γ ^ r) *
      (z ^ U.size * G U) ≤
      ∑' As : { As : List PlaneForest // As.length = r + 2 }, attached z G U k As.1 := by
  let t := z * μ
  have hid : bfsForestSum t γ ^ (r+2) + bonus t γ δ * bfsForestSum t γ ^ r =
      bfsTailSum t γ * bfsForestSum t γ * bfsForestSum t γ ^ r := by
    have hid' : bfsForestSum t γ + δ * (bfsTreeSum t γ * bfsTailSum t γ) =
        bfsTailSum t γ := by
      rw [bfsForestSum_eq]
      conv_rhs => rw [bfsTailSum_eq]
      rw [hγ]
      ring
    rw [← hid', pow_add]
    unfold bonus
    ring
  rw [hid]
  refine (mul_le_mul_of_nonneg_right (sum_spine t γ r) zero_le).trans ?_
  rw [← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  rintro ⟨As, hAs⟩
  have hlen : As.length = cutSpineLen U k + 1 := by omega
  have hsz := size_attachAtCut U k As hk (by omega)
  have hG := spine_attach h0 h1 U k hk As hlen (by omega)
  dsimp only [attached, t]
  rw [hsz, pow_add, ← scale_spine]
  calc
    _ = z ^ U.size * z ^ totalSize As * (spineWeight μ γ As * G U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG zero_le

lemma at_cut {δ : ENNReal} (hγ : γ = 1 + δ)
    (h0 : ∀ U Up, IsLeafAdd U Up → μ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * G U ≤ G Up)
    (z : ENNReal) (U : PlaneForest) (k r : ℕ)
    (hk : k ≤ U.size) (hr : r ≤ cutSpineLen U k) :
    bfsForestSum (z * μ) γ ^ (r + 1) * (z ^ U.size * G U) +
      (if 0 < r ∧ cutSpineLen U k = r then
        bonus (z * μ) γ δ * bfsForestSum (z * μ) γ ^ (r-1) * (z ^ U.size * G U)
       else 0) ≤
      ∑' As : { As : List PlaneForest // As.length = 1 + r }, attached z G U k As.1 := by
  split_ifs with h
  · obtain ⟨pos, hc⟩ := h
    cases r with
    | zero => omega
    | succ r =>
      rw [← add_mul, Nat.add_comm 1 (r+1)]
      exact full_cut_sum hγ h0 h1 z U k r hk hc
  · rw [add_zero, Nat.add_comm r 1, ← tsum_listBfsWeight, ← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    rintro ⟨As, hAs⟩
    have hlen : As.length ≤ 1 + cutSpineLen U k := by omega
    have hsz := size_attachAtCut U k As hk hlen
    have hG := G_attachAtCut_ge h0 h1 U k As hk hlen
    dsimp only [attached]
    rw [hsz, pow_add, ← listBfsWeight_mul_pow]
    calc
      _ = z ^ U.size * z ^ totalSize As * (listBfsWeight μ γ As * G U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG zero_le


variable {S Sp : PlaneForest} {kS : ℕ}

noncomputable def safe (kS : ℕ) (p : AdmPair S) :=
  safeSpineLen p.1 S p.2.1 (posFalse p.2.1 kS)

noncomputable def full (kS : ℕ) (p : AdmPair S) :=
  cutSpineLen p.1 ((p.2.1.take (posFalse p.2.1 kS)).count true)

private theorem sum_bound (hS : PostLeafEmbed S Sp kS)
    {δ : ENNReal} (hγ : γ = 1 + δ)
    (h0 : ∀ U Up, IsLeafAdd U Up → μ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * G U ≤ G Up)
    (z : ENNReal) :
    (∑' k : ℕ, bfsForestSum (z * μ) γ ^ (k + 1) *
      subWeight z G S (fun p => safe kS p = k)) +
    (∑' k : ℕ, bonus (z * μ) γ δ * bfsForestSum (z * μ) γ ^ k *
      subWeight z G S (fun p => safe kS p = k+1 ∧ full kS p = k+1)) ≤
    T_op z G Sp := by
  let Dom := Σ p : AdmPair S, { As : List PlaneForest // As.length = 1 + safe kS p }
  let φ : Dom → AdmPair Sp := fun ⟨⟨U, ⟨w, hw⟩⟩, ⟨As, hAs⟩⟩ =>
    ⟨(mapAttach kS U w As).1, ⟨(mapAttach kS U w As).2, mapAttach_admissible hS hw hAs.le⟩⟩
  have hinj : Function.Injective φ := by
    rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨As₁, hAs₁⟩⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨As₂, hAs₂⟩⟩ heq
    have hprod : mapAttach kS U₁ w₁ As₁ = mapAttach kS U₂ w₂ As₂ :=
      Prod.ext (congrArg Sigma.fst heq) (congrArg (fun p : AdmPair Sp => p.2.1) heq)
    rcases mapAttach_injective hS.hk hw₁ hw₂ hAs₁ hAs₂ hprod with ⟨rfl, rfl, rfl⟩
    rfl
  let w : AdmPair S → ENNReal := fun p => z ^ p.1.size * G p.1
  let F := bfsForestSum (z * μ) γ
  let Δ := bonus (z * μ) γ δ
  let base : AdmPair S → ENNReal := fun p => F ^ (safe kS p + 1) * w p
  let bonusAt : AdmPair S → ENNReal := fun p =>
    if 0 < safe kS p ∧ full kS p = safe kS p then Δ * F ^ (safe kS p - 1) * w p else 0
  have hs : (∑' p : AdmPair S, base p) =
      ∑' k : ℕ, F ^ (k + 1) * subWeight z G S (fun p => safe kS p = k) := by
    let e : (Σ k : ℕ, { p : AdmPair S // safe kS p = k }) ≃ AdmPair S :=
      { toFun := fun ⟨_, ⟨p, _⟩⟩ => p
        invFun := fun p => ⟨safe kS p, ⟨p, rfl⟩⟩
        left_inv := fun ⟨k, ⟨p, hk⟩⟩ => by subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr
    intro k
    unfold subWeight
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    rintro ⟨p, hp⟩
    dsimp only [e, Equiv.coe_fn_mk, base, w]
    rw [hp]
  have hb : (∑' k : ℕ, Δ * F ^ k *
      subWeight z G S (fun p => safe kS p = k+1 ∧ full kS p = k+1)) ≤
      ∑' p, bonusAt p := by
    let D := Σ k : ℕ, { p : AdmPair S // safe kS p = k+1 ∧ full kS p = k+1 }
    let inc : D → AdmPair S := fun v => v.2.1
    have inj : Function.Injective inc := by
      rintro ⟨k, ⟨p, hp⟩⟩ ⟨l, ⟨q, hq⟩⟩ he
      change p = q at he
      subst q
      have hkl : k = l := Nat.succ.inj (hp.1.symm.trans hq.1)
      subst l
      rfl
    let b : D → ENNReal := fun v => Δ * F ^ v.1 * w v.2.1
    have hsum : (∑' v, b v) = ∑' k : ℕ, Δ * F ^ k *
        subWeight z G S (fun p => safe kS p = k+1 ∧ full kS p = k+1) := by
      rw [tsum_sigma' b]
      apply tsum_congr
      intro k
      dsimp only [subWeight, b, w]
      rw [ENNReal.tsum_mul_left]
    rw [← hsum]
    refine tsum_le_tsum_of_inj inc inj _ _ ?_
    rintro ⟨k, ⟨p, hp⟩⟩
    simp [inc, b, bonusAt, hp]
  refine (add_le_add hs.ge hb).trans ?_
  rw [← tsum_add]
  let g : Dom → ENNReal := fun d => z ^ (φ d).1.size * G (φ d).1
  refine le_trans ?_ (tsum_le_tsum_of_inj φ hinj g _ (fun _ => le_refl _))
  rw [tsum_sigma' g]
  apply tsum_le_tsum
  rintro ⟨U, ⟨word, hw⟩⟩
  have hkU : (word.take (posFalse word kS)).count true ≤ U.size := by
    have h := count_take_mono true word (posFalse_le_length word kS)
    rwa [List.take_length, hw.1] at h
  exact at_cut hγ h0 h1 z U _ _ hkU
    (safeSpineLen_le_cutSpineLen U S word (posFalse word kS))


/-- The first slot also has a left sibling when the cut spine has length one. -/
private lemma first_slot (U : PlaneForest) (k : ℕ) (hk : k ≤ U.size)
    (hc : cutSpineLen U k = 1) :
    IsLeafSiblingAdd U (attachAtCut U k (leafStepAs 1)) := by
  induction hn : U.size using Nat.strong_induction_on generalizing U k with
  | ind n ih =>
    match U, k with
    | _, 0 => simp [cutSpineLen, cutSpinePreIdxs] at hc
    | [], _ + 1 => simp at hk
    | PNode.node C :: ts, k + 1 =>
      simp only [PlaneForest.size_cons, PNode.size_node] at hn hk
      rw [attachAtCut.eq_def]
      dsimp only
      split_ifs with hlt heq
      · rw [cutSpineLen_cons_lt C ts hlt] at hc
        have hi := ih (PlaneForest.size C) (by omega) C k (by omega) hc rfl
        exact IsLeafSiblingAdd.inside [] ts C _ hi
      · rw [cutSpineLen_cons_eq C ts heq] at hc
        have hnil := right_spine_zero C (by omega)
        subst C
        exact IsLeafSiblingAdd.sib [] ts
      · rw [cutSpineLen_cons_gt C ts (by omega)] at hc
        have hi := ih (PlaneForest.size ts) (by omega) ts
          (k - PlaneForest.size C) (by omega) hc rfl
        exact IsLeafSiblingAdd.append_left [PNode.node C] hi

lemma next_slot (U : PlaneForest) (k r : ℕ) (hk : k ≤ U.size)
    (hc : cutSpineLen U k = r + 1) :
    IsLeafSiblingAdd U (attachAtCut U k (leafStepAs (r + 1))) := by
  cases r with
  | zero => exact first_slot U k hk hc
  | succ r => exact isLeafSiblingAdd_attachAtCut_leafStep U k _ hk (by omega) hc

private lemma tail_ineq (hkS : kS ≤ S.size)
    {δ : ENNReal} (hγ : γ = 1 + δ)
    (h0 : ∀ U Up, IsLeafAdd U Up → μ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ * G U ≤ G Up)
    (z : ENNReal) (k : ℕ) :
    let c := subWeight z G S (fun p => safe kS p = k + 1 ∧ full kS p = k + 1)
    z * μ * subWeight z G S (fun p => k ≤ safe kS p) + z * μ * δ * c ≤ c := by
  intro c
  let D := { p : AdmPair S // k ≤ safe kS p }
  let active : AdmPair S → Prop := fun p => safe kS p = k + 1 ∧ full kS p = k + 1
  let C := { p : AdmPair S // active p }
  let φ : D → C := fun ⟨⟨U, ⟨w, hw⟩⟩, h⟩ =>
    let h1' : 1 ≤ k + 1 := by omega
    let h2' : k + 1 ≤ 1 + safeSpineLen U S w (posFalse w kS) := by
      change k ≤ safeSpineLen U S w (posFalse w kS) at h
      omega
    ⟨⟨(mapStep1 kS (k+1) U w).1,
        ⟨(mapStep1 kS (k+1) U w).2, mapStep1_admissible hw h1' h2'⟩⟩,
      (mapStep1_props hkS hw h1' h2').2.2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨⟨U, ⟨w, hw⟩⟩, hu⟩ ⟨⟨V, ⟨v, hv⟩⟩, hv'⟩ he
    have hprod : mapStep1 kS (k+1) U w = mapStep1 kS (k+1) V v :=
      Prod.ext (congrArg (fun x : C => x.1.1) he) (congrArg (fun x : C => x.1.2.1) he)
    change k ≤ safeSpineLen U S w (posFalse w kS) at hu
    change k ≤ safeSpineLen V S v (posFalse v kS) at hv'
    rcases mapStep1_injective hkS (by omega) hw hv (by omega) (by omega) hprod with ⟨rfl, rfl⟩
    rfl
  let mass : AdmPair S → ENNReal := fun p => z ^ p.1.size * G p.1
  let extra : D → ENNReal := fun p =>
    if safe kS p.1 = k + 1 ∧ full kS p.1 = k + 1 then z * μ * δ * mass p.1 else 0
  have lower : z * μ * δ * c ≤ ∑' p : D, extra p := by
    let inc : C → D := fun p => ⟨p.1, le_trans (Nat.le_succ k) p.2.1.ge⟩
    have inj : Function.Injective inc := fun x y he =>
      Subtype.ext (congrArg (fun p : D => p.1) he)
    dsimp only [c, subWeight]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum_of_inj inc inj _ _ ?_
    rintro ⟨p, hp⟩
    dsimp only [active] at hp
    simp only [extra, inc, hp, mass]
    exact le_refl _
  change z * μ * (∑' p : D, mass p.1) + _ ≤ ∑' p : C, mass p.1
  rw [← ENNReal.tsum_mul_left]
  refine (add_le_add (le_refl _) lower).trans ?_
  rw [← tsum_add]
  refine tsum_le_tsum_of_inj φ hinj _ _ ?_
  rintro ⟨⟨U, ⟨w, hw⟩⟩, h⟩
  set i := (w.take (posFalse w kS)).count true
  have hi : i ≤ U.size := by
    have hv := count_take_mono true w (posFalse_le_length w kS)
    rwa [List.take_length, hw.1] at hv
  have hk : k + 1 ≤ 1 + cutSpineLen U i := by
    change k ≤ safeSpineLen U S w (posFalse w kS) at h
    have ht := safeSpineLen_le_cutSpineLen U S w (posFalse w kS)
    dsimp only [i]
    omega
  let V := attachAtCut U i (leafStepAs (k + 1))
  have hsz : V.size = U.size + 1 := by
    dsimp only [V]
    rw [size_attachAtCut U i _ hi (by rw [leafStepAs_length (by omega)]; exact hk),
        totalSize_leafStepAs]
  let p : AdmPair S := ⟨U, ⟨w, hw⟩⟩
  change z * μ * (z ^ U.size * G U) +
      (if safe kS p = k + 1 ∧ full kS p = k + 1
       then z * μ * δ * (z ^ U.size * G U) else 0) ≤ z ^ V.size * G V
  rw [hsz, pow_succ']
  split_ifs with ha
  · have hG := h1 U V (next_slot U i k hi ha.2)
    calc
      _ = z * z ^ U.size * (γ * μ * G U) := by rw [hγ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG zero_le
  · have hG := h0 U V (isLeafAdd_attachAtCut_leafStep U i _ hi (by omega) hk)
    calc
      _ = z * z ^ U.size * (μ * G U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG zero_le


local notation "R" => ENNReal.ofReal

private lemma tail_ident (z : ENNReal) (G : PlaneForest → ENNReal)
    (S : PlaneForest) (kS k : ℕ) :
    (∑' j : ℕ, subWeight z G S (fun p => safe kS p = k + j)) =
      subWeight z G S (fun p => k ≤ safe kS p) := by
  have h := subWeight_tail_eq z G S (fun _ => True) (safe kS) k
  simpa only [true_and] using h

private theorem weighted_bound (hS : PostLeafEmbed S Sp kS)
    {z μ₀ μ₁ Φ q : ℝ} (hz : 0 < z) (hμ : 0 < μ₀) (hm : μ₀ ≤ μ₁)
    (hden : 0 < 1 - (z * μ₁ - z * μ₀))
    (ht : z * μ₀ / (1 - (z * μ₁ - z * μ₀)) < 1 / 4)
    (hq0 : 0 < q) (hq2 : q < 1 / 2)
    (hqt : q * (1 - q) < z * μ₀ / (1 - (z * μ₁ - z * μ₀)))
    (hΦ : 1 < Φ) (hqΦ : q * Φ < 1)
    (hF : R Φ ≤ bfsForestSum (R z * R μ₀) (R (μ₁ / μ₀)))
    (h0 : ∀ U Up, IsLeafAdd U Up → R μ₀ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → R μ₁ * G U ≤ G Up)
    (hfin : T_op (R z) G Sp ≠ ⊤) (hadd : IsLeafAdd S Sp) :
    let t := z * μ₀ / (1 - (z * μ₁ - z * μ₀))
    R (Φ + (Φ - 1) * Φ * (t / (1 - q)) / (1 - q * Φ) +
      z * (μ₁ - μ₀) / (1 - (z * μ₁ - z * μ₀)) * (Φ - 1) * Φ / (1 - q * Φ)) *
      T_op (R z) G S ≤ T_op (R z) G Sp := by
  intro t
  let δ := μ₁ / μ₀ - 1
  let γ := R (μ₁ / μ₀)
  let Δ := δ * (Φ - 1) * Φ
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((one_le_div hμ).mpr hm)
  have hγ : γ = 1 + R δ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hδ]
    dsimp [δ, γ]
    ring_nf
  have hγμ : γ * R μ₀ = R μ₁ := by
    dsimp only [γ]
    rw [← ENNReal.ofReal_mul (div_nonneg (hμ.le.trans hm) hμ.le), div_mul_cancel₀ _ hμ.ne']
  have h1' : ∀ U Up, IsLeafSiblingAdd U Up → γ * R μ₀ * G U ≤ G Up := by
    rw [hγμ]
    exact h1
  let wE : ℕ → ENNReal := fun k => subWeight (R z) G S (fun p => safe kS p = k)
  let pE : ℕ → ENNReal := fun k =>
    subWeight (R z) G S (fun p => safe kS p = k ∧ full kS p = k)
  have hpwE : ∀ k, pE k ≤ wE k := by
    intro k
    unfold pE wE subWeight
    let inc := fun p : { p : AdmPair S // safe kS p = k ∧ full kS p = k } =>
      (⟨p.1, p.2.1⟩ : { p : AdmPair S // safe kS p = k })
    exact tsum_le_tsum_of_inj inc
      (fun _ _ e => Subtype.ext (congrArg (fun x => x.val) e)) _ _ (fun _ => le_refl _)
  have hb : R Δ ≤ bonus (R z * R μ₀) γ (R δ) := by
    have hpart : R (Φ - 1) ≤ bfsTreeSum (R z * R μ₀) γ * bfsTailSum (R z * R μ₀) γ := by
      apply ENNReal.le_of_add_le_add_left (a := 1) ENNReal.one_ne_top
      rw [← bfsForestSum_eq]
      convert hF using 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
      ring_nf
    dsimp only [Δ, bonus]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hδ]
    exact mul_le_mul' (mul_le_mul' (le_refl _) hpart) hF
  have hsumE : (∑' k, R (Φ ^ (k + 1)) * wE k) +
      (∑' k : ℕ, R Δ * R Φ ^ k * pE (k+1)) ≤ T_op (R z) G Sp := by
    refine le_trans (add_le_add ?_ ?_) (sum_bound hS hγ h0 h1' (R z))
    · apply tsum_le_tsum
      intro k
      dsimp only
      rw [ENNReal.ofReal_pow (by linarith)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left hF _) zero_le
    · apply tsum_le_tsum
      intro k
      dsimp only
      exact mul_le_mul_of_nonneg_right (mul_le_mul' hb (pow_le_pow_left hF k)) zero_le
  have hsumNe := ne_top_of_le_ne_top hfin hsumE
  have hΦNe := (ENNReal.add_ne_top.mp hsumNe).1
  have hSNe := ne_top_of_le_ne_top hfin (T_op_le_of_isLeafAdd (z := R z) (G := G) hadd)
  have hwNe (k : ℕ) : wE k ≠ ⊤ := by
    have h := le_tsum wE k
    have he : (∑' j, wE j) = T_op (R z) G S :=
      tsum_subWeight_nat (R z) G S (safe kS)
    rw [he] at h
    exact ne_top_of_le_ne_top hSNe h
  have hpNe (k : ℕ) : pE k ≠ ⊤ := ne_top_of_le_ne_top (hwNe k) (hpwE k)
  let w := fun k => (wE k).toReal
  let p := fun k => (pE k).toReal
  have hw (k : ℕ) : 0 ≤ w k := ENNReal.toReal_nonneg
  have hpw (k : ℕ) : p k ≤ w k := ENNReal.toReal_mono (hwNe k) (hpwE k)
  have ht0 : 0 < t := div_pos (mul_pos hz hμ) hden
  have hrec (k : ℕ) : t * tailSum w k ≤ p (k + 1) := by
    let W := subWeight (R z) G S (fun p => k ≤ safe kS p)
    have hWNe : W ≠ ⊤ := by
      dsimp only [W]
      rw [← tail_ident]
      apply ne_top_of_le_ne_top hSNe
      rw [← tsum_subWeight_nat (R z) G S (safe kS)]
      exact tsum_comp_le_tsum_of_injective
        (fun i j (h : k + i = k + j) => by omega) wE
    have hW : W.toReal = tailSum w k := by
      dsimp only [W, tailSum, w]
      rw [← tail_ident, ENNReal.tsum_toReal_eq (fun j => hwNe (k + j))]
    have he : R (z * μ₀) * W + R (z * μ₁ - z * μ₀) * pE (k + 1) ≤ pE (k + 1) := by
      have hδ' : z * μ₁ - z * μ₀ = z * μ₀ * δ := by dsimp [δ]; field_simp
      rw [hδ', ENNReal.ofReal_mul (show 0 ≤ z * μ₀ by positivity),
        ENNReal.ofReal_mul hz.le]
      exact tail_ineq hS.hk hγ h0 h1' (R z) k
    have hr := ENNReal.toReal_mono (hpNe _) he
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWNe)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hpNe _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by nlinarith : 0 ≤ z * μ₁ - z * μ₀), hW] at hr
    dsimp only [t, p]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    linarith
  have hsumΦ : Summable (fun k => Φ ^ (k + 1) * w k) := by
    refine (ENNReal.summable_toReal hΦNe).congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hrec' (k : ℕ) : t * tailSum w k ≤ w (k + 1) := (hrec k).trans (hpw _)
  have hmain := step2_real_bound (t1 := t) hw hw (le_refl w) ht0 (le_refl _)
    (by simp) (by simpa using ht) hq0 hq2 (by simpa using hqt)
    hΦ hqΦ hsumΦ (hrec' 0) (fun k _ => by simpa using hrec' k)
  let correction := z * (μ₁ - μ₀) / (1 - (z * μ₁ - z * μ₀)) * (Φ - 1) * Φ / (1 - q * Φ)
  have hbonus : correction * tailSum w 0 ≤
      (∑' k : ℕ, R Δ * R Φ ^ k * pE (k+1)).toReal := by
    have hΔ : 0 ≤ Δ := mul_nonneg (mul_nonneg hδ (by linarith)) (by linarith)
    have hqΦ0 : 0 ≤ q * Φ := by positivity
    have hstep := tailSum_ge_of_rec hw (weighted_sum_ge_abel hw hΦ hsumΦ).1
      ht0 ht hq0.le hq2 hqt.le (k0 := 0) (fun k _ => hrec' k)
    have hpow (k : ℕ) : q ^ k * tailSum w 0 ≤ tailSum w k := by
      simpa using tailSum_pow_ge hw hq0.le hstep k
    let c := Δ * t * tailSum w 0
    have hgeom : Summable (fun k : ℕ => (q * Φ) ^ k * c) :=
      (summable_geometric_of_lt_one hqΦ0 hqΦ).mul_right c
    have hlower (k : ℕ) : (q * Φ) ^ k * c ≤ (R Δ * R Φ ^ k * pE (k+1)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hΔ, ENNReal.toReal_ofReal (by linarith)]
      calc
        _ = Δ * Φ ^ k * (t * (q ^ k * tailSum w 0)) := by dsimp [c]; rw [mul_pow]; ring
        _ ≤ Δ * Φ ^ k * (t * tailSum w k) := by gcongr; exact hpow k
        _ ≤ _ := mul_le_mul_of_nonneg_left (hrec k) (by positivity)
    have hseries := hgeom.tsum_le_tsum hlower
      (ENNReal.summable_toReal (ENNReal.add_ne_top.mp hsumNe).2)
    have hn (k : ℕ) : R Δ * R Φ ^ k * pE (k+1) ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        (hpNe _)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hqΦ0 hqΦ, ← ENNReal.tsum_toReal_eq hn] at hseries
    refine le_trans (le_of_eq ?_) hseries
    dsimp only [correction, c, Δ, δ, t]
    have hq1 : 0 < 1 - q * Φ := by linarith
    field_simp
  have hsum := ENNReal.toReal_mono hfin hsumE
  rw [ENNReal.toReal_add hΦNe (ENNReal.add_ne_top.mp hsumNe).2,
      ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hwNe k))] at hsum
  have hpow (k : ℕ) : (R (Φ ^ (k + 1)) * wE k).toReal = Φ ^ (k + 1) * w k := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hpow] at hsum
  have heq : (T_op (R z) G S).toReal = tailSum w 0 := by
    rw [tailSum_zero, ← tsum_subWeight_nat (R z) G S (safe kS), ENNReal.tsum_toReal_eq hwNe]
  have hθ : 0 ≤ Φ + (Φ - 1) * Φ * (t / (1 - q)) / (1 - q * Φ) +
      z * (μ₁ - μ₀) / (1 - (z * μ₁ - z * μ₀)) * (Φ - 1) * Φ / (1 - q * Φ) := by
    have : 0 ≤ Φ - 1 := by linarith
    have : 0 ≤ μ₁ - μ₀ := by linarith
    have : 0 < 1 - q := by linarith
    have : 0 < 1 - q * Φ := by linarith
    positivity
  rw [← ENNReal.ofReal_toReal hSNe, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul hθ, heq, add_mul]
  exact ENNReal.ofReal_le_ofReal ((add_le_add hmain hbonus).trans hsum)

end SiblingFull

/-- Both leaf insertion inequalities with the extra contribution from a
nonempty penultimate attachment at every positive cut length. -/
theorem prop_leaf_full {z μ₀ μ₁ T2_lo q_eff_lo θ : ℝ}
    (hz0 : 0 < z) (hz8 : 8 * z < 1)
    (hμ0 : 1 < μ₀) (hμ0_cond : μ₀ * (μ₀ - 1) / ((2 * μ₀ - 1) ^ 2) ≤ z)
    (hμ01 : μ₀ ≤ μ₁) (hμ1_cond : μ₁ ≤ (1 - 3 * z) / (1 - 4 * z))
    (hT2_pos : 0 < T2_lo) (hgT : (μ₁ / μ₀) * T2_lo < 1)
    (hmid : 2 * (μ₁ / μ₀) * T2_lo < 1 + (μ₁ / μ₀ - 1) * (z * μ₀))
    (hquad : (μ₁ / μ₀) * T2_lo * T2_lo - (1 + (μ₁ / μ₀ - 1) * (z * μ₀)) * T2_lo + z * μ₀ > 0)
    (hden : 0 < 1 - (z * μ₁ - z * μ₀))
    (hteff4 : z * μ₀ / (1 - (z * μ₁ - z * μ₀)) < 1 / 4)
    (hq0 : 0 < q_eff_lo) (hq2 : q_eff_lo < 1 / 2)
    (hqt : q_eff_lo * (1 - q_eff_lo) < z * μ₀ / (1 - (z * μ₁ - z * μ₀)))
    (hqΦ : q_eff_lo * (1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)) < 1)
    (hθ :
      let Φ := 1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)
      let t := z * μ₀ / (1 - (z * μ₁ - z * μ₀))
      θ ≤ Φ + (Φ - 1) * Φ * (t / (1 - q_eff_lo)) / (1 - q_eff_lo * Φ) +
        z * (μ₁ - μ₀) / (1 - (z * μ₁ - z * μ₀)) * (Φ - 1) * Φ / (1 - q_eff_lo * Φ)) :
    (∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp) ∧
    (∀ S Sp S₂, IsLeafAdd S Sp → θ * H z S S₂ ≤ H z Sp S₂) := by
  have hright : ∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp := by
    intro S₁ S Sp hadd
    let G0 : PlaneForest → ENNReal := fun T => (f S₁ T : ENNReal)
    have hG0_mono : ∀ U Up, IsLeafAdd U Up → G0 U ≤ G0 Up := fun U Up h => by
      dsimp [G0]; exact_mod_cast f_mono_right h
    let G1 : PlaneForest → ENNReal := T_op (ENNReal.ofReal z) G0
    have hG1_0 : ∀ U Up, IsLeafAdd U Up → ENNReal.ofReal μ₀ * G1 U ≤ G1 Up :=
      fun U Up h => transfer_psi0 hz0 (by linarith) hμ0 hμ0_cond hG0_mono h
    have hG1_1 : ∀ U Up, IsLeafSiblingAdd U Up → ENNReal.ofReal μ₁ * G1 U ≤ G1 Up := by
      intro U Up h
      refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hμ1_cond) zero_le) ?_
      exact transfer_psi1 hz0 (by linarith) hG0_mono h
    have hγ : 1 ≤ μ₁ / μ₀ := (one_le_div (by linarith)).mpr hμ01
    let Φ := 1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)
    have hF : ENNReal.ofReal Φ ≤
        bfsForestSum (ENNReal.ofReal z * ENNReal.ofReal μ₀) (ENNReal.ofReal (μ₁ / μ₀)) := by
      rw [← ENNReal.ofReal_mul hz0.le]
      exact bfsForestSum_ge_of_cert (mul_pos hz0 (by linarith)) hγ hT2_pos hgT hmid hquad
    have hΦ : 1 < Φ := lt_add_of_pos_right _ (div_pos hT2_pos (by linarith))
    rcases exists_postLeafEmbed hadd with ⟨kS, hS⟩
    have hstep2 := SiblingFull.weighted_bound hS hz0 (by linarith) hμ01 hden hteff4
      hq0 hq2 hqt hΦ hqΦ hF hG1_0 hG1_1 (H_enn_ne_top hz0 hz8 S₁ Sp) hadd
    have hθE : ENNReal.ofReal θ * H_enn (ENNReal.ofReal z) S₁ S ≤ H_enn (ENNReal.ofReal z) S₁ Sp :=
      le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hθ) zero_le) hstep2
    have hne1 := H_enn_ne_top hz0 hz8 S₁ S
    have hne2 := H_enn_ne_top hz0 hz8 S₁ Sp
    have hto := ENNReal.toReal_mono hne2 hθE
    by_cases hθ0 : 0 ≤ θ
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0] at hto; exact hto
    · have := H_nonneg z S₁ S; have := H_nonneg z S₁ Sp; nlinarith
  refine ⟨hright, fun S Sp S₂ hadd => ?_⟩
  rw [H_mirror_symm z S S₂, H_mirror_symm z Sp S₂]
  exact hright S₂.mirror S.mirror Sp.mirror hadd.mirror


end Av1324C30aLB
