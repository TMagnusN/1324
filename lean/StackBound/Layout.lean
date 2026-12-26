module

public import StackBound.Degrees

@[expose] public section

open Finset Av1324C30aUB
namespace StackBound
noncomputable section

variable {n k m : ℕ} {p : Av213 k} {q : Av132 m}

abbrev redEdge (q : Av132 m) (i j : Fin m) : Prop :=
  Edge (dual q.1) (OrderDual.toDual i) (OrderDual.toDual j)
abbrev redKids (q : Av132 m) (i : Fin m) : Finset (Fin m) :=
  children (α := (Fin m)ᵒᵈ) (dual q.1) (OrderDual.toDual i)

@[simp] lemma mem_redKids {i j : Fin m} : j ∈ redKids q i ↔ redEdge q i j :=
  mem_children (p := dual q.1) (i := OrderDual.toDual i) (j := OrderDual.toDual j)

structure Layout (n : ℕ) {k m : ℕ} (p : Av213 k) (q : Av132 m) where
  b : Fin k → ℕ
  r : Fin m → ℕ
  bMono : StrictMono b
  rMono : StrictMono r
  bLt : ∀ i, b i < n
  rLt : ∀ i, r i < n
  sep : ∀ i j, b i ≠ r j
  cover : ∀ t, t < n → (∃ i, b i = t) ∨ (∃ i, r i = t)
  safe : ∀ i j x y, Edge p.1 i j → redEdge q y x →
    r x < b i → b i < r y → r y < b j → False

namespace Layout
variable (L : Layout n p q)

/-- Blue children still to come, promised by parents at or after cut a. -/
def pending (a t : ℕ) : Finset (Fin k) := by
  classical
  exact univ.filter (fun j => t ≤ L.b j ∧
    ∃ i, a ≤ L.b i ∧ L.b i < t ∧ Edge p.1 i j)

/-- Red roots born since cut a that have not yet acquired a parent. -/
def free (a t : ℕ) : Finset (Fin m) := by
  classical
  exact univ.filter (fun x => a ≤ L.r x ∧ L.r x < t ∧
    ∀ y, redEdge q y x → t ≤ L.r y)

@[simp] theorem pending_iff {a t : ℕ} {j : Fin k} :
    j ∈ L.pending a t ↔ t ≤ L.b j ∧ ∃ i, a ≤ L.b i ∧ L.b i < t ∧ Edge p.1 i j := by
  classical
  simp [pending]

@[simp] theorem free_iff {a t : ℕ} {x : Fin m} :
    x ∈ L.free a t ↔ a ≤ L.r x ∧ L.r x < t ∧ ∀ y, redEdge q y x → t ≤ L.r y := by
  classical
  simp [free]

theorem free_at_blue (i : Fin k) : L.free (L.b i) (L.b i + 1) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨h1,h2,_⟩ := (L.free_iff).mp hx
  exact L.sep i x (by omega)

theorem blue_slots (a : ℕ) (i : Fin k) (ha : a ≤ L.b i) :
    deg p.1 i ≤ (L.pending a (L.b i+1)).card ∧
    (L.pending a (L.b i)).card + deg p.1 i ≤ (L.pending a (L.b i+1)).card + 1 := by
  have add : children p.1 i ⊆ L.pending a (L.b i+1) := by
    intro j hj
    have e := mem_children.mp hj
    exact (L.pending_iff).mpr ⟨L.bMono e.1,i,ha,by omega,e⟩
  have keep : (L.pending a (L.b i)).erase i ⊆ L.pending a (L.b i+1) := by
    intro j hj
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    obtain ⟨le,x,hx,hxi,ex⟩ := (L.pending_iff).mp h
    exact (L.pending_iff).mpr ⟨lt_of_le_of_ne le (L.bMono.injective.ne ne.symm),
        x,hx,by omega,ex⟩
  have dis : Disjoint ((L.pending a (L.b i)).erase i) (children p.1 i) := by
    apply disjoint_left.mpr
    intro j hj hc
    obtain ⟨_,x,_,hli,ex⟩ := L.pending_iff.mp (mem_erase.mp hj).2
    exact hli.ne (congrArg L.b (unique_source ex (mem_children.mp hc)))
  have h := card_le_card (union_subset keep add)
  rw [card_union_of_disjoint dis, card_erase_eq_ite] at h
  unfold deg
  exact ⟨card_le_card add, by split at h <;> omega⟩

theorem blue_keeps (a : ℕ) (i : Fin k) :
    (L.free a (L.b i+1)).card ≤ (L.free a (L.b i)).card := by
  apply card_le_card
  intro x hx
  obtain ⟨h1,h2,h3⟩ := L.free_iff.mp hx
  have ne := L.sep i x
  exact L.free_iff.mpr ⟨h1,by omega,fun y e => Nat.le_of_succ_le (h3 y e)⟩

theorem red_keeps (a : ℕ) (y : Fin m) :
    (L.pending a (L.r y)).card ≤ (L.pending a (L.r y+1)).card := by
  apply card_le_card
  intro j hj
  obtain ⟨le,i,h1,h2,e⟩ := L.pending_iff.mp hj
  have ne := L.sep j y
  exact L.pending_iff.mpr ⟨by omega,i,h1,by omega,e⟩

theorem red_slots (a : ℕ) (y : Fin m) (hp : 0 < (L.pending a (L.r y)).card) :
    (redKids q y).card ≤ (L.free a (L.r y)).card ∧
    (L.free a (L.r y+1)).card + (redKids q y).card ≤ (L.free a (L.r y)).card + 1 := by
  obtain ⟨j,hj⟩ := card_pos.mp hp
  obtain ⟨le,i,hi,hiy,e⟩ := L.pending_iff.mp hj
  have sub : redKids q y ⊆ L.free a (L.r y) := by
    intro x hx
    have rx := mem_redKids.mp hx
    have xy : x < y := rx.1
    refine L.free_iff.mpr ⟨?_,L.rMono xy,?_⟩
    · by_contra! lt
      exact L.safe i j x y e rx (lt.trans_le hi) hiy (lt_of_le_of_ne le (L.sep j y).symm)
    · intro z ez
      have hzy : z = y := unique_source (p := dual q.1) ez rx
      exact le_of_eq (congrArg L.r hzy.symm)
  have keep : L.free a (L.r y+1) ⊆ insert y (L.free a (L.r y) \ redKids q y) := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := L.free_iff.mp hx
    by_cases eq : x = y
    · exact mem_insert.mpr (Or.inl eq)
    refine mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨L.free_iff.mpr ⟨h1,?_,?_⟩,?_⟩))
    · have ne := L.rMono.injective.ne eq
      omega
    · exact fun z ez => Nat.le_of_succ_le (h3 z ez)
    · exact fun h => Nat.not_succ_le_self _ (h3 y (mem_redKids.mp h))
  have h := (card_le_card keep).trans (card_insert_le _ _)
  have hh := card_sdiff_add_card_eq_card sub
  exact ⟨card_le_card sub,by omega⟩

end Layout


def paint (D : Domino n) (i : ℕ) : Bool :=
  if h : i < n then domColorX D ⟨i,h⟩ else false

theorem ofDomino {c : Fin (n+1)} (D : DominoWithCut n c) :
    ∃ L : Layout n (domBluePerm' D) (domRedPerm' D),
      (∀ i, paint D.1 (L.b i) = true) ∧ (∀ j, paint D.1 (L.r j) = false) := by
  let B := domBlueSet D.1
  let R := domRedSet D.1
  let π := D.1.1.1
  let u := D.1.1.2.val
  have hb : B.card = n - c.val := by rw [domBlueSet_card, D.2]
  have hr : R.card = c.val := by rw [domRedSet_card, D.2]
  let eb := B.orderIsoOfFin hb
  let er := R.orderIsoOfFin hr
  let b := fun i => (eb i).val
  let r := fun j => (er j).val
  have above (i) : u ≤ (π (b i)).val := (mem_filter.mp (eb i).property).2
  have below (j) : (π (r j)).val < u := (mem_filter.mp (er j).property).2
  have dis (i j) : (b i).val ≠ (r j).val := by
    intro e
    have a := above i
    rw [show b i = r j from Fin.ext e] at a
    exact (below j).not_ge a
  refine ⟨{
    b := fun i => (b i).val, r := fun j => (r j).val
    bMono := fun _ _ lt => eb.strictMono lt
    rMono := fun _ _ lt => er.strictMono lt
    bLt := fun i => (b i).isLt
    rLt := fun j => (r j).isLt
    sep := dis
    cover := ?_, safe := ?_ },?_,?_⟩
  · intro t ht
    let x : Fin n := ⟨t,ht⟩
    rcases le_or_gt u (π x).val with hx|hx
    · have mem : x ∈ B := mem_filter.mpr ⟨mem_univ _,hx⟩
      left
      exact ⟨eb.symm ⟨x,mem⟩,congrArg (fun y : B => y.val.val) (eb.apply_symm_apply _)⟩
    · have mem : x ∈ R := mem_filter.mpr ⟨mem_univ _,hx⟩
      right
      exact ⟨er.symm ⟨x,mem⟩,congrArg (fun y : R => y.val.val) (er.apply_symm_apply _)⟩
  · intro i j x y e f h1 h2 h3
    have pij : π (b i) < π (b j) := (stdPerm_lt_iff π B hb i j).mp e.2.1
    have pxy : π (r x) < π (r y) := (stdPerm_lt_iff π R hr x y).mp f.2.1
    exact D.1.2.1 (r x) (b i) (r y) (b j) h1 h2 h3
      ⟨pxy,Fin.lt_def.mpr ((below y).trans_le (above i)),pij⟩
  · intro i
    change paint D.1 (b i).val = true
    simp only [paint, dite_eq_left (b i).isLt, Fin.eta, domColorX, decide_eq_true_eq]
    exact above i
  · intro j
    change paint D.1 (r j).val = false
    simp only [paint, dite_eq_left (r j).isLt, Fin.eta, domColorX, decide_eq_false_iff_not]
    exact (below j).not_ge

end
end StackBound

