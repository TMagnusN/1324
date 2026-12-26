module

public import Av1324C30aLB.WeightedSibling

/-!
# Two siblings at once

Two consecutive leaf siblings give a larger weight than the product of
two single sibling bounds.  A finite system of inequalities measures the
safe spine after the first insertion and again after the second one.
-/

@[expose] public section

namespace Av1324C30aLB

inductive IsPairAdd : PlaneForest → PlaneForest → Prop
  | sib (A B : PlaneForest) :
      IsPairAdd (A ++ [PNode.node []] ++ B)
        (A ++ [PNode.node [], PNode.node [], PNode.node []] ++ B)
  | inside (A B C Cp : PlaneForest) :
      IsPairAdd C Cp →
      IsPairAdd (A ++ [PNode.node C] ++ B) (A ++ [PNode.node Cp] ++ B)

lemma IsPairAdd.append_left (L : PlaneForest) {S Sp : PlaneForest} (h : IsPairAdd S Sp) :
    IsPairAdd (L ++ S) (L ++ Sp) := by
  cases h with
  | sib A B => simpa [List.append_assoc] using IsPairAdd.sib (L ++ A) B
  | inside A B C D h => simpa [List.append_assoc] using IsPairAdd.inside (L ++ A) B C D h

inductive IsLeafThirdAdd : PlaneForest → PlaneForest → Prop
  | sib (A B : PlaneForest) :
      IsLeafThirdAdd (A ++ [PNode.node [], PNode.node []] ++ B)
        (A ++ [PNode.node [], PNode.node [], PNode.node []] ++ B)
  | inside (A B C Cp : PlaneForest) :
      IsLeafThirdAdd C Cp →
      IsLeafThirdAdd (A ++ [PNode.node C] ++ B) (A ++ [PNode.node Cp] ++ B)

lemma IsLeafThirdAdd.append_left (L : PlaneForest) {S Sp : PlaneForest}
    (h : IsLeafThirdAdd S Sp) : IsLeafThirdAdd (L ++ S) (L ++ Sp) := by
  cases h with
  | sib A B => simpa [List.append_assoc] using IsLeafThirdAdd.sib (L ++ A) B
  | inside A B C D h => simpa [List.append_assoc] using IsLeafThirdAdd.inside (L ++ A) B C D h

namespace Twin

open SiblingFull SiblingFlow
local notation "R" => ENNReal.ofReal

variable {A S V T U : PlaneForest} {i : ℕ} {w : List Bool} {G : PlaneForest → ENNReal}

/-- The two possible positions of identical leaves supply the ancestry
relations without any further tree traversal. -/
private lemma link (h : PostLeafEmbed A S i)
    (ha : PostLeafEmbed S V i) (hb : PostLeafEmbed S V (i+1)) :
    PostLeafSibEmbed S V (i+1) := by
  refine ⟨hb, by omega, ?_, ?_⟩
  · simpa using h.leaf_no_desc
  · intro j hj
    simp only [Nat.add_sub_cancel]
    have hi : i < S.size := by have := h.hk; have := h.hsize; omega
    by_cases he : j = i
    · subst j
      rw [show skipIdx (i+1) i = i by simp [skipIdx],
        ha.leaf_no_desc (i+1) (by have := hb.hsize; omega), h.leaf_no_desc _ hi]
    · have hskip : skipIdx (i+1) j = skipIdx i j := by
        unfold skipIdx
        split_ifs <;> omega
      rw [hskip]
      simpa [skipIdx] using ha.anc_iff j i hj hi

private structure Chain (S mid T : PlaneForest) where
  base : PlaneForest
  idx : ℕ
  h0 : PostLeafEmbed base S idx
  h1 : PostLeafEmbed S mid idx
  h2 : PostLeafEmbed S mid (idx+1)
  h3 : PostLeafEmbed mid T (idx+1)
  h4 : PostLeafEmbed mid T (idx+2)
  h5 : PostLeafEmbed mid T idx

private inductive Triple : PlaneForest → PlaneForest → PlaneForest → Prop
  | sib (A B : PlaneForest) :
      Triple (A ++ [PNode.node []] ++ B) (A ++ [PNode.node [], PNode.node []] ++ B)
        (A ++ [PNode.node [], PNode.node [], PNode.node []] ++ B)
  | inside (A B U V W : PlaneForest) :
      Triple U V W →
      Triple (A ++ [PNode.node U] ++ B) (A ++ [PNode.node V] ++ B)
        (A ++ [PNode.node W] ++ B)

private lemma chain (h : Triple S V T) : Nonempty (Chain S V T) := by
  induction h with
  | sib A B =>
    let L : PlaneForest := [PNode.node []]
    refine ⟨A ++ B, A.size, postLeafEmbed_root A B, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [L, List.append_assoc] using postLeafEmbed_root A (L ++ B)
    · simpa [L, PlaneForest.size_append, List.append_assoc] using postLeafEmbed_root (A ++ L) B
    · simpa [L, PlaneForest.size_append, List.append_assoc] using postLeafEmbed_root (A ++ L) (L ++ B)
    · simpa [L, PlaneForest.size_append, List.append_assoc, ← Nat.add_assoc] using
        postLeafEmbed_root (A ++ L ++ L) B
    · simpa [L, List.append_assoc] using postLeafEmbed_root A (L ++ L ++ B)
  | inside A B C C' Cp _ ih =>
    obtain ⟨W⟩ := ih
    refine ⟨A ++ [PNode.node W.base] ++ B, A.size + W.idx,
      postLeafEmbed_inside A B _ _ _ W.h0, postLeafEmbed_inside A B _ _ _ W.h1,
      ?_, ?_, ?_, postLeafEmbed_inside A B _ _ _ W.h5⟩
    · simpa [Nat.add_assoc] using postLeafEmbed_inside A B _ _ _ W.h2
    · simpa [Nat.add_assoc] using postLeafEmbed_inside A B _ _ _ W.h3
    · simpa [Nat.add_assoc] using postLeafEmbed_inside A B _ _ _ W.h4

lemma pair_embeddings (h : IsPairAdd S T) :
    ∃ V i, PostLeafSibEmbed S V i ∧ PostLeafSibEmbed V T (i+1) := by
  have ht : ∃ V, Triple S V T := by
    induction h with
    | sib A B => exact ⟨_, Triple.sib A B⟩
    | inside A B C Cp _ ih =>
      obtain ⟨V,hv⟩ := ih
      exact ⟨_, Triple.inside A B _ _ _ hv⟩
  obtain ⟨V,hv⟩ := ht
  obtain ⟨W⟩ := chain hv
  exact ⟨V, W.idx+1, link W.h0 W.h1 W.h2, link W.h2 W.h3 W.h4⟩

lemma third_embeddings (h : IsLeafThirdAdd V T) :
    ∃ S i, PostLeafSibEmbed S V i ∧ PostLeafSibEmbed V T (i+1) ∧ PostLeafSibEmbed V T i := by
  have ht : ∃ S, Triple S V T := by
    induction h with
    | sib A B => exact ⟨_, Triple.sib A B⟩
    | inside A B C Cp _ ih =>
      obtain ⟨U,hu⟩ := ih
      exact ⟨_, Triple.inside A B _ _ _ hu⟩
  obtain ⟨U,hu⟩ := ht
  obtain ⟨W⟩ := chain hu
  exact ⟨U, W.idx+1, link W.h0 W.h1 W.h2, link W.h2 W.h3 W.h4, link W.h1 W.h5 W.h3⟩



private lemma safe_prefix {v : List Bool} {j r : ℕ}
    (hw : j ≤ w.length) (hv : j ≤ v.length) (h : w.take j = v.take j)
    (ha : ∀ a b, a < (v.take j).count false → b < (v.take j).count false →
      isProperAnc ((postPaths V)[a]!) ((postPaths V)[b]!) =
        isProperAnc ((postPaths S)[a]!) ((postPaths S)[b]!))
    (hs : IsSafeSpine U S w j r) : IsSafeSpine U V v j r := by
  have hget (a : Fin v.length) (haj : a.val < j) :
      w[a.val]'(by omega) = v[a] := by
    have ht : (w.take j)[a.val]'(by simp [hw]; omega) = (v.take j)[a.val]'(by simp [hv]; omega) :=
      getElem_congr h rfl _
    simpa using ht
  have htake (a : Fin v.length) (haj : a.val < j) : w.take a.val = v.take a.val := by
    have ht := congrArg (List.take a.val) h
    simpa only [List.take_take, Nat.min_eq_left haj.le] using ht
  intro a b c hab hbc hc ha' hb' hc' hr
  have hb : b.val < j := lt_trans hbc hc
  have ha0 : a.val < j := lt_trans hab hb
  have hca : (v.take c.val).count false < (v.take j).count false :=
    count_take_strictMono false v c.isLt hc hc'
  have haa : (v.take a.val).count false < (v.take j).count false :=
    count_take_strictMono false v a.isLt ha0 ha'
  rw [ha _ _ hca haa, ← htake a ha0, ← htake c hc]
  exact hs ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ hab hbc hc
    ((hget _ ha0).trans ha') ((hget _ hb).trans hb') ((hget _ hc).trans hc')
    (by simpa only [htake b hb] using hr)

lemma keep_prefix (h : PostLeafEmbed S V i)
    (hw : Admissible U S w) :
    let v := spliceFT w (posFalse w i) 0
    safeSpineLen U V v (posFalse w i) = safeSpineLen U S w (posFalse w i) := by
  intro v
  set j := posFalse w i
  have hj := posFalse_le_length w i
  have hv : j ≤ v.length := by dsimp only [v, j]; rw [spliceFT_length hj]; omega
  have ht : v.take j = w.take j := spliceFT_take_lt hj (le_refl _)
  have hjf : (w.take j).count false = i :=
    count_false_take_posFalse w i (by rw [hw.2.1]; exact h.hk)
  have ha (a b : ℕ) (ha : a < i) (hb : b < i) :
      isProperAnc ((postPaths V)[a]!) ((postPaths V)[b]!) =
        isProperAnc ((postPaths S)[a]!) ((postPaths S)[b]!) := by
    simpa [skipIdx, ha, hb] using h.anc_iff a b (ha.trans_le h.hk) (hb.trans_le h.hk)
  have he (r : ℕ) :
      decide (IsSafeSpine U V v j r) = decide (IsSafeSpine U S w j r) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · apply safe_prefix hv hj ht
      rw [hjf]
      exact fun a b hu hv => (ha a b hu hv).symm
    · apply safe_prefix hj hv ht.symm
      rw [ht, hjf]
      exact ha
  unfold safeSpineLen
  rw [ht, funext he]

def place (h : PostLeafSibEmbed S V i) (p : AdmPair S) : AdmPair V :=
  ⟨p.1, ⟨spliceFT p.2.1 (posFalse p.2.1 i) 0, by
    have h' := mapAttach_admissible h.toPostLeafEmbed p.2.2
      (As := []) (by simp)
    have aux (U : PlaneForest) (k : ℕ) : attachAtCut U k [] = U :=
      attachAtCut_replicate_nil U k 0
    simpa [mapAttach, totalSize, aux] using h'⟩⟩

lemma place_same (h : PostLeafSibEmbed S V i) (p : AdmPair S) :
    adj (i+1) (place h p) = true ∧ safe (i+1) (place h p) = safe i p := by
  have hpos := mapAttach_posFalse (As := []) h.hk p.2.2.2.1
  simp only [totalSize, add_zero] at hpos
  have hs := safeSpineLen_eq_at_leaf_sib (place h p).2.2
    (show 1 ≤ i+1 by omega) (by have := h.hsize; have := h.hk; omega) rfl
    (by simpa using h.leaf_no_desc)
  simp only [Nat.add_sub_cancel, place] at hs
  simp only [place, adj, safe, Nat.add_sub_cancel, hpos.1, hpos.2, decide_eq_true_eq,
    true_and]
  rw [hpos.1] at hs
  rw [← hs]
  exact keep_prefix h.toPostLeafEmbed p.2.2

lemma inj_place (h : PostLeafSibEmbed S V i) : Function.Injective (place h) := by
  rintro ⟨U, ⟨w, hw⟩⟩ ⟨U', ⟨v,hv⟩⟩ e
  have hU : U = U' := congrArg Sigma.fst e
  have hW : spliceFT w (posFalse w i) 0 = spliceFT v (posFalse v i) 0 :=
    congrArg (fun p : AdmPair V => p.2.1) e
  have lift (T : PlaneForest) (w : List Bool) (n : ℕ) :
      mapAttach i T w (List.replicate n []) = (T, spliceFT w (posFalse w i) 0) := by
    simp [mapAttach, totalSize_replicate_nil, attachAtCut_replicate_nil]
  have heq : mapAttach i U w (List.replicate (1 + safeSpineLen U S w (posFalse w i)) []) =
      mapAttach i U' v (List.replicate (1 + safeSpineLen U' S v (posFalse v i)) []) := by
    rw [lift, lift, hU, hW]
  rcases mapAttach_injective h.hk hw hv (by simp) (by simp) heq with ⟨rfl, rfl, _⟩
  rfl

lemma place_full (h : PostLeafSibEmbed S V i) (p : AdmPair S) :
    full (i+1) (place h p) = full i p := by
  have hpos := mapAttach_posFalse (As := []) h.hk p.2.2.2.1
  simp only [totalSize, add_zero] at hpos
  have hj := posFalse_le_length p.2.1 i
  simp only [full, place, hpos.2]
  rw [spliceFT_take_mid hj (le_refl _) (by omega)]
  simp


private abbrev Extra (S : PlaneForest) (i : ℕ) :=
  { p : AdmPair S // adj i p = false ∧ safe i p = 0 }

private lemma gap (h : PostLeafSibEmbed S V i) (p : Extra S i) :
    posFalse p.1.2.1 (i - 1) + 1 < posFalse p.1.2.1 i := by
  have hlt := posFalse_strictMono p.1.2.1 (show i - 1 < i by have := h.hk_pos; omega)
    (by rw [p.1.2.2.2.1]; exact h.hk)
  have hne := p.2.1
  simp only [adj, decide_eq_false_iff_not] at hne
  omega

private def move (h : PostLeafSibEmbed S V i) (p : Extra S i) : AdmPair V :=
  ⟨p.1.1, ⟨spliceFT p.1.2.1 (posFalse p.1.2.1 i - 1) 0, by
    have hv := mapB0_admissible (A1 := []) h p.1.2.2 (gap h p)
    have aux (U : PlaneForest) (k : ℕ) : attachAtCut U k [[]] = U :=
      attachAtCut_replicate_nil U k 1
    simpa [mapB0, aux] using hv⟩⟩

private lemma moved (h : PostLeafSibEmbed S V i) (p : Extra S i) :
    adj (i+1) (move h p) = false ∧ safe (i+1) (move h p) = 0 := by
  let w := p.1.2.1
  let U := p.1.1
  set J := posFalse w i
  let v := spliceFT w (J - 1) 0
  have hgap : posFalse w (i - 1) + 1 < J := gap h p
  have hJ := posFalse_le_length w i
  have hd : J - 1 ≤ w.length := by omega
  have hI' := mapB0_posFalse (A1 := []) h.hk_pos h.hk p.1.2.2.2.1 hgap
  simp only [PlaneForest.size_nil, add_zero] at hI'
  have hpos : posFalse v i = J - 1 ∧ posFalse v (i+1) = J + 1 := hI'
  constructor
  · change decide (posFalse v (i+1) = posFalse v (i+1-1) + 1) = false
    rw [decide_eq_false_iff_not, Nat.add_sub_cancel]
    omega
  · have htrue : w[J - 1]'(by omega) = true :=
      getElem_true_between_posFalse (w := w) (p := J-1) h.hk_pos
        (h.hk.trans_eq p.1.2.2.2.1.symm) (by omega) (by omega)
    have hs : safeSpineLen U S w J = 0 := p.2.2
    rw [safeSpineLen_eq_cutSpineLen_of_prev_true p.1.2.2 (by omega) hJ htrue] at hs
    have ht : (v.take (J + 1)).count true = (w.take J).count true := by
      have he := spliceFT_take_ge (M := 0) hd (show J-1+1+0 ≤ J+1 by omega)
      have hc := count_append_take_drop true w (show J - 1 ≤ J by omega)
      dsimp only [v]
      rw [he]
      simp only [List.count_append, List.replicate_zero, List.count_nil, add_zero,
        show ([false] : List Bool).count true = 0 by decide, show J + 1 - (J - 1 + 1) = J - (J-1) by omega]
      exact hc
    change safeSpineLen U V v (posFalse v (i + 1)) = 0
    rw [hpos.2]
    apply Nat.eq_zero_of_le_zero
    have hle := safeSpineLen_le_cutSpineLen U V v (J + 1)
    rwa [ht, hs] at hle

private lemma inj_move (h : PostLeafSibEmbed S V i) : Function.Injective (move h) := by
  rintro ⟨⟨U, ⟨w, hw⟩⟩, hp⟩ ⟨⟨U', ⟨v, hv⟩⟩, hq⟩ e
  let p : Extra S i := ⟨⟨U, ⟨w, hw⟩⟩, hp⟩
  let q : Extra S i := ⟨⟨U', ⟨v, hv⟩⟩, hq⟩
  have hU : U = U' := congrArg Sigma.fst e
  have hW : spliceFT w (posFalse w i - 1) 0 = spliceFT v (posFalse v i - 1) 0 :=
    congrArg (fun p : AdmPair V => p.2.1) e
  have aux (T : PlaneForest) (k : ℕ) : attachAtCut T k [[]] = T :=
    attachAtCut_replicate_nil T k 1
  have he : mapB0 i U w [] = mapB0 i U' v [] := by simp only [mapB0, aux, hU, PlaneForest.size_nil, hW]
  rcases mapB0_injective h hw hv (gap h p) (gap h q) he with ⟨rfl, rfl, _⟩
  rfl


/-- Delete an inserted red leaf by retaining the relative order of all
the old letters. The red ranks on the right skip the inserted rank. -/
lemma remove_red (h : PostLeafEmbed S V i)
    {U : PlaneForest} {w : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (hcnt : (w.take j).count false = i)
    (hw : Admissible U V (spliceFT w j 0)) : Admissible U S w := by
  let v := spliceFT w j 0
  have hT : w.count true = U.size := by simpa only [spliceFT_count_true, add_zero] using hw.1
  have hF : w.count false = S.size := by
    have h1 := hw.2.1
    rw [spliceFT_count_false, h.hsize] at h1
    omega
  have hlen : v.length = w.length + 1 := by simp [v, spliceFT_length hj]
  let f : Fin w.length → Fin v.length := fun p => ⟨skipIdx j p.val, by
    rw [hlen]
    exact skipIdx_lt hj p.isLt⟩
  have mono : StrictMono f := fun _ _ h => skipIdx_strictMono j h
  have get (p : Fin w.length) : v[f p] = w[p] := by
    dsimp only [f, v]
    by_cases hlt : p.val < j
    · simp only [skipIdx, hlt, ↓reduceIte]
      exact spliceFT_getElem_lt (M := 0) hj hlt
    · simp only [skipIdx, hlt, ↓reduceIte]
      simpa using spliceFT_getElem_ge (M := 0) (p := p.val+1) hj (by omega) (by omega)
  have counts (p : Fin w.length) (b : Bool) :
      (v.take (f p).val).count b =
        (w.take p.val).count b + (if p.val < j ∨ b = true then 0 else 1) := by
    dsimp only [f, v]
    by_cases hlt : p.val < j
    · simp only [skipIdx, hlt, true_or, ↓reduceIte, add_zero]
      rw [spliceFT_take_lt hj hlt.le]
    · simp only [skipIdx, hlt, false_or, ↓reduceIte]
      rw [spliceFT_take_ge hj (by omega)]
      simp only [List.count_append, List.replicate_zero, List.count_nil, add_zero,
        Nat.add_sub_add_right]
      have ht := count_append_take_drop b w (show j ≤ p.val by omega)
      cases b <;> simp at ht ⊢ <;> omega
  have rankF (p : Fin w.length) (hp : w[p] = false) :
      (v.take (f p).val).count false = skipIdx i ((w.take p.val).count false) := by
    rw [counts]
    by_cases hlt : p.val < j
    · have hr := count_take_strictMono false w p.isLt hlt hp
      have hc : (w.take p.val).count false < i := by omega
      simp [skipIdx, hlt, hc]
    · have hr := count_take_mono false w (show j ≤ p.val by omega)
      have hc : ¬(w.take p.val).count false < i := by omega
      simp [skipIdx, hlt, hc]
  have bound (p : Fin w.length) (hp : w[p] = false) : (w.take p.val).count false < S.size := by
    have hr := count_take_strictMono false w p.isLt p.isLt hp
    rw [List.take_length, hF] at hr
    exact hr
  refine ⟨hT, hF, ?_⟩
  intro a b c d hab hbc hcd ha hb hc hd
  have hv := hw.2.2 (f a) (f b) (f c) (f d) (mono hab) (mono hbc) (mono hcd)
    ((get a).trans ha) ((get b).trans hb) ((get c).trans hc) ((get d).trans hd)
  change ¬ (_ ∧ _) at hv
  rw [show ((spliceFT w j 0).take (f c).val).count false = _ from rankF c hc,
      show ((spliceFT w j 0).take (f a).val).count false = _ from rankF a ha,
      h.anc_iff _ _ (bound c hc) (bound a ha),
      show ((spliceFT w j 0).take (f b).val).count true = _ from counts b true,
      show ((spliceFT w j 0).take (f d).val).count true = _ from counts d true] at hv
  simpa using hv

private abbrev Silent (V : PlaneForest) (i : ℕ) :=
  { p : AdmPair V // adj (i+1) p = true ∧ adj i p = false ∧ safe (i+1) p = 0 }

lemma unplace (h : PostLeafSibEmbed S V i) (q : AdmPair V) (hlast : adj (i+1) q = true) :
    ∃ p : AdmPair S, place h p = q ∧ adj i p = adj i q := by
  rcases q with ⟨U,⟨v,hv⟩⟩
  simp only [adj, decide_eq_true_eq, Nat.add_sub_cancel] at hlast
  set j := posFalse v i
  let w := v.take j ++ v.drop (j+1)
  have hr : i < v.count false := by rw [hv.2.1, h.hsize]; have := h.hk; omega
  have hj : j < v.length := posFalse_lt_length v i hr
  have hlen : (v.take j).length = j := List.length_take_of_le hj.le
  have hcount : (v.take j).count false = i := count_false_take_posFalse v i hr.le
  have hjw : j ≤ w.length := by dsimp [w]; rw [List.length_append, hlen]; omega
  have htake : w.take j = v.take j := by
    dsimp only [w]
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  have hdrop : w.drop j = v.drop (j+1) := by
    dsimp only [w]
    rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero]
    rw [List.drop_eq_nil_of_le hlen.le, List.nil_append]
  have hsplice : spliceFT w j 0 = v := by
    unfold spliceFT
    rw [htake, hdrop, List.replicate_zero, List.append_nil, List.append_assoc]
    have hf : v[j] = false := getElem_posFalse v i hr
    simpa [List.drop_eq_getElem_cons hj, hf] using List.take_append_drop j v
  have hw := remove_red h.toPostLeafEmbed hjw (by rw [htake, hcount])
    (U := U) (by rw [hsplice]; exact hv)
  have hwpos : posFalse w i = j := by
    have ht : posFalse (v.drop (j+1)) 0 = 0 := by
      rw [← hlast]
      exact posFalse_drop_eq_zero_of_posFalse v (i+1) hr
    dsimp only [w]
    rw [posFalse_append, hcount, hlen]
    simp [ht]
  have hwprev : posFalse w (i-1) = posFalse v (i-1) := by
    have hle : i - 1 < i := by have := h.hk_pos; omega
    have hold := posFalse_append (v.take j) (v.drop j) (i-1)
    rw [List.take_append_drop, hcount] at hold
    dsimp only [w]
    rw [posFalse_append, hcount, hold]
    simp [hle]
  let p : AdmPair S := ⟨U, ⟨w, hw⟩⟩
  have he : place h p = (⟨U,⟨v,hv⟩⟩ : AdmPair V) := by
    simp only [p, place, hwpos, hsplice]
  refine ⟨p, he, ?_⟩
  simp only [adj, p, hwpos, hwprev, j]

lemma place_adj (h : PostLeafSibEmbed S V i) (p : AdmPair S) :
    adj i (place h p) = adj i p := by
  obtain ⟨q, he, ha⟩ := unplace h _ (place_same h p).1
  exact ha.symm.trans (congrArg (adj i) (inj_place h he))

private lemma unplace_zero (h : PostLeafSibEmbed S V i) (q : Silent V i) :
    ∃ p : Extra S i, place h p.1 = q.1 := by
  obtain ⟨p, he, ha⟩ := unplace h q.1 q.2.1
  have hs := (place_same h p).2
  rw [he, q.2.2.2] at hs
  exact ⟨⟨p, ha.trans q.2.2.1, hs.symm⟩, he⟩

/-- Shift the final blue letter in the gap one place right. -/
theorem swap (h : PostLeafSibEmbed S V i) (z : ENNReal) (G : PlaneForest → ENNReal) :
    subWeight z G V (fun p => adj (i+1) p = true ∧ adj i p = false ∧ safe (i+1) p = 0) ≤
      subWeight z G V (fun p => adj (i+1) p = false ∧ safe (i+1) p = 0) := by
  choose pre hp using unplace_zero h
  let φ : Silent V i → Extra V (i+1) := fun q => ⟨move h (pre q), moved h (pre q)⟩
  have inj : Function.Injective φ := by
    intro a b he
    have hp' : pre a = pre b := inj_move h (congrArg Subtype.val he)
    exact Subtype.ext ((hp a).symm.trans ((congrArg (fun p => place h p.1) hp').trans (hp b)))
  refine tsum_le_tsum_of_inj φ inj _ _ ?_
  intro q
  have he : (pre q).1.1 = q.1.1 := congrArg Sigma.fst (hp q)
  change z ^ q.1.1.size * G q.1.1 ≤ z ^ (pre q).1.1.size * G (pre q).1.1
  rw [he]

end Twin
end Av1324C30aLB
