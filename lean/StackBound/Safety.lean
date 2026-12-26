module

public import StackBound.Layout
public import StackBound.Core

@[expose] public section

namespace StackBound
open Av1324C30aUB Finset
noncomputable section

namespace Machine
variable {M : Machine}

lemma valid_parts (h : M.valid) :
    0 < M.states ∧ M.view 0 = [] ∧ (∀ b, M.codeOK b) ∧
      ∀ s, s < M.states → ∀ d, d ≤ M.cap → M.blueOK s d ∧ M.redOK s d := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,fun b => by cases b; exact h.1.2; exact h.1.1.2,h.2⟩

lemma code_lt (h : M.valid) (b : Bool) (u : List ℕ) : M.code b u < M.size b := by
  have v := (valid_parts h).2.2.1 b
  simp only [codeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff] at v
  induction u with
  | nil => exact v.1
  | cons d u ih => exact v.2 _ (min_le_right d M.cap) _ ih
end Machine

namespace Layout
variable {n k m : ℕ} {p : Av213 k} {q : Av132 m} (L : Layout n p q)
variable {M : Machine}

def Holds (M : Machine) (t s : ℕ) : Prop :=
  s < M.states ∧ ∀ w ∈ M.view s, ∃ a ≤ t,
    w.1 ≤ (L.pending a t).card ∧ (L.free a t).card ≤ w.2

lemma initial (hm : M.valid) : L.Holds M 0 0 := by
  obtain ⟨hs,hv,_⟩ := Machine.valid_parts hm
  exact ⟨hs,by simp [hv]⟩

lemma blue (hm : M.valid) (i : Fin k) {s : ℕ} (hs : L.Holds M (L.b i) s) :
    L.Holds M (L.b i + 1) (M.step true s (deg p.1 i)) := by
  let d := deg p.1 i
  have hh := ((Machine.valid_parts hm).2.2.2 _ hs.1 _ (min_le_right d M.cap)).1
  simp only [Machine.blueOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,List.any_eq_true] at hh
  refine ⟨hh.1,?_⟩
  intro w hw
  rcases hh.2 w hw with fresh|⟨u,hu,ub,ur⟩
  · refine ⟨L.b i,by omega,?_,?_⟩
    · exact fresh.trans ((min_le_left _ _).trans (L.blue_slots _ i le_rfl).1)
    · rw [L.free_at_blue, card_empty]
      exact Nat.zero_le _
  · obtain ⟨a,ha,bb,rr⟩ := hs.2 u hu
    have h := (L.blue_slots a i ha).2
    change _ + d ≤ _ at h
    exact ⟨a,by omega,by omega,(L.blue_keeps a i).trans (rr.trans ur)⟩

lemma red (hm : M.valid) (y : Fin m) {s : ℕ} (hs : L.Holds M (L.r y) s) :
    L.Holds M (L.r y + 1) (M.step false s (redKids q y).card) := by
  let d := (redKids q y).card
  have hh := ((Machine.valid_parts hm).2.2.2 _ hs.1 _ (min_le_right d M.cap)).2
  unfold Machine.redOK at hh
  dsimp only at hh
  split at hh
  · rename_i lt
    simp only [List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at hh
    refine ⟨lt,?_⟩
    intro w hw
    obtain ⟨u,hu,upos,wb,wr⟩ := hh w hw
    obtain ⟨a,ha,bb,rr⟩ := hs.2 u hu
    have h := (L.red_slots a y (upos.trans_le bb)).2
    change _ + d ≤ _ at h
    exact ⟨a,by omega,wb.trans (bb.trans (L.red_keeps a y)),by omega⟩
  · simp only [List.any_eq_true,decide_eq_true_eq] at hh
    obtain ⟨u,hu,hpos,lt⟩ := hh
    obtain ⟨a,_,bb,rr⟩ := hs.2 u hu
    have h : d ≤ u.2 := (L.red_slots a y (hpos.trans_le bb)).1.trans rr
    exact False.elim (lt.not_ge ((min_le_left _ _).trans h))

end Layout


def rest {k : ℕ} (b d : Fin k → ℕ) (t : ℕ) : List ℕ :=
  (List.ofFn fun i => if t ≤ b i then [d i] else []).flatten

lemma rest_zero {k : ℕ} (b d : Fin k → ℕ) : rest b d 0 = List.ofFn d := by
  induction k with
  | zero => simp [rest]
  | succ k ih =>
    rw [rest,List.ofFn_succ,List.ofFn_succ (f := d)]
    simpa only [rest,Nat.zero_le, ite_true, List.flatten_cons,List.singleton_append] using
      congrArg (List.cons (d 0)) (ih (fun j => b j.succ) (fun j => d j.succ))

lemma rest_same {k : ℕ} {b : Fin k → ℕ} (d : Fin k → ℕ) {t : ℕ}
    (h : ∀ i, b i ≠ t) : rest b d t = rest b d (t+1) := by
  unfold rest
  congr 2
  funext i
  have hi := h i
  split <;> split <;> first | rfl | omega

lemma rest_cons {k : ℕ} {b : Fin k → ℕ} (hb : StrictMono b) (d : Fin k → ℕ) (i : Fin k) :
    rest b d (b i) = d i :: rest b d (b i+1) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have eq := rest_same (b := fun a : Fin k => b a.succ) (fun a => d a.succ)
        (t := b 0) (fun a => (hb (Fin.succ_pos a)).ne')
      rw [rest,rest,List.ofFn_succ,List.ofFn_succ]
      simp only [le_refl,ite_true,Nat.not_succ_le_self,ite_false,List.flatten_cons,
        List.singleton_append,List.nil_append]
      exact congrArg (List.cons (d 0)) eq
    · have lt := hb (Fin.succ_pos j)
      rw [rest,rest,List.ofFn_succ,List.ofFn_succ]
      simp only [lt.not_ge, (show ¬b j.succ + 1 ≤ b 0 by omega),ite_false,
        List.flatten_cons,List.nil_append]
      exact ih (hb.comp (Fin.strictMono_succ)) (fun a => d a.succ) j

namespace Machine
/-- The first step can be taken from either nonempty word, provided the
machine does not reject. Zero fuel counts the one empty continuation. -/
def nextSet (M : Machine) (b : Bool) (s : ℕ) (u : List ℕ)
    (f : ℕ → List ℕ → Finset (List Bool)) : Finset (List Bool) :=
  match u with
  | [] => ∅
  | d :: ds =>
    if M.step b s d < M.states then
      (f (M.step b s d) ds).image (List.cons b)
    else ∅

def paths (M : Machine) : ℕ → ℕ → List ℕ → List ℕ → Finset (List Bool)
  | 0,_,_,_ => {[]}
  | l+1,s,u,v =>
      M.nextSet true s u (fun t w => M.paths l t w v) ∪
      M.nextSet false s v (fun t w => M.paths l t u w)

lemma mem_next {M : Machine} {s d : ℕ} {b : Bool} {u : List ℕ} {w : List Bool}
    {f : ℕ → List ℕ → Finset (List Bool)}
    (ht : M.step b s d < M.states) (h : w ∈ f (M.step b s d) u) :
    b :: w ∈ M.nextSet b s (d::u) f := by
  simp only [nextSet, ite_eq_left ht]
  exact mem_image_of_mem _ h
end Machine

def colours (c : ℕ → Bool) (t : ℕ) : ℕ → List Bool
  | 0 => []
  | l+1 => c t :: colours c (t+1) l

@[simp] lemma len_colours (c : ℕ → Bool) (t l : ℕ) : (colours c t l).length = l := by
  induction l generalizing t with
  | zero => rfl
  | succ l ih => simp [colours,ih]

lemma get_colour (c : ℕ → Bool) (t l i : ℕ) (hi : i < l) :
    (colours c t l)[i]'(by simpa using hi) = c (t+i) := by
  induction l generalizing t i with
  | zero => omega
  | succ l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [colours,List.getElem_cons_succ]
      exact (ih (t+1) i (by omega)).trans (congrArg c (by omega))



variable {n k m : ℕ} {p : Av213 k} {q : Av132 m} {M : Machine}

theorem Layout.accepts (L : Layout n p q) (hm : M.valid) (c : ℕ → Bool)
    (hb : ∀ i, c (L.b i) = true) (hr : ∀ i, c (L.r i) = false) :
    colours c 0 n ∈ M.paths n 0 (blueCode p) (redCode q) := by
  let db := deg p.1
  let dr := fun y : Fin m => (redKids q y).card
  suffices aux : ∀ l t s : ℕ, t+l=n → L.Holds M t s →
      colours c t l ∈ M.paths l s (rest L.b db t) (rest L.r dr t) by
    have h := aux n 0 0 (Nat.zero_add _) (L.initial hm)
    rw [rest_zero,rest_zero] at h
    exact h
  intro l
  induction l with
  | zero =>
    intro t s _ _
    simp [colours,Machine.paths]
  | succ l ih =>
    intro t s ht hs
    rcases L.cover t (by omega) with ⟨i,rfl⟩ | ⟨y,rfl⟩
    · rw [colours,hb,Machine.paths,rest_cons L.bMono db i,
          rest_same dr (fun j => (L.sep i j).symm)]
      apply mem_union.mpr
      left
      have ok := L.blue hm i hs
      exact Machine.mem_next ok.1 (ih _ _ (by omega) ok)
    · rw [colours,hr,Machine.paths,rest_cons L.rMono dr y,
          rest_same db (fun i => L.sep i y)]
      apply mem_union.mpr
      right
      have ok := L.red hm y hs
      exact Machine.mem_next ok.1 (ih _ _ (by omega) ok)

theorem F_bound (hm : M.valid) (t : Fin (n+1)) (σ : Av213 (n-t.val)) (τ : Av132 t.val) :
    F_dom t σ τ ≤ (M.paths n 0 (blueCode σ) (redCode τ)).card := by
  unfold F_dom
  apply Finset.card_le_card_of_injOn
    (fun D : DominoWithCut n t => colours (paint D.1) 0 n)
  · intro D hD
    obtain ⟨hσ,hτ⟩ := (mem_filter.mp hD).2
    obtain ⟨L,hb,hr⟩ := ofDomino D
    rw [← hσ,← hτ]
    exact L.accepts hm _ hb hr
  · intro D hD E hE eq
    apply domino_eq_of_fiber_colorX hD hE
    funext i
    have hc : colours (paint D.1) 0 n = colours (paint E.1) 0 n := eq
    have he := congrArg (fun w : List Bool => w[i.val]?) hc
    have hDlen : i.val < (colours (paint D.1) 0 n).length := by simp
    have hElen : i.val < (colours (paint E.1) 0 n).length := by simp
    change (colours (paint D.1) 0 n)[i.val]? = (colours (paint E.1) 0 n)[i.val]? at he
    rw [List.getElem?_eq_getElem hDlen, List.getElem?_eq_getElem hElen,
        get_colour _ _ _ _ i.isLt, get_colour _ _ _ _ i.isLt] at he
    simpa only [Nat.zero_add,paint,dite_eq_left i.isLt,Fin.eta,Option.some.injEq] using he

end
end StackBound

