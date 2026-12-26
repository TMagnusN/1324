module

public import C30aV2.GreedyDoubleInterleave
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset Av1324C30aUB
namespace StackBound
noncomputable section

section Encoding
variable {α : Type} [LinearOrder α] [Fintype α]

/-- Edge from the last earlier entry smaller than the child to the child. -/
def Edge (p : α → α) (i j : α) : Prop :=
  i < j ∧ p i < p j ∧ ∀ a, i < a → a < j → ¬p a < p j

def children (p : α → α) (i : α) : Finset α := by
  classical
  exact univ.filter (Edge p i)

def deg (p : α → α) (i : α) := (children p i).card

@[simp] theorem mem_children {p : α → α} {i j : α} :
    j ∈ children p i ↔ Edge p i j := by
  classical
  simp [children]

omit [Fintype α] in
theorem unique_source {p : α → α} {i k j : α}
    (h : Edge p i j) (g : Edge p k j) : i = k := by
  rcases lt_trichotomy i k with l|l|l
  · exact False.elim (h.2.2 k l g.1 g.2.1)
  · exact l
  · exact False.elim (g.2.2 i l h.1 h.2.1)

theorem sum_deg_le (p : α → α) : ∑ i, deg p i ≤ Fintype.card α := by
  have h : (↑(univ : Finset α) : Set α).PairwiseDisjoint (children p) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr (fun _ hi hj =>
      hij (unique_source (mem_children.mp hi) (mem_children.mp hj)))
  unfold deg
  rw [← Finset.card_biUnion h]
  exact card_le_univ _

def Good (p : α → α) : Prop :=
  ∀ i j k, i < j → j < k → p i < p k → ¬ p j < p i

theorem recover_at {p q : Equiv.Perm α} (hp : Good p)
    {i j : α} (ij : i < j) (hd : deg p i = deg q i)
    (hs : ∀ a b, i < a → i < b → (p a < p b ↔ q a < q b))
    (pij : p i < p j) : q i < q j := by
  classical
  let I := univ.filter (fun a => i < a ∧ a ≤ j)
  have jI : j ∈ I := by simp [I,ij]
  obtain ⟨y,hy,small⟩ := exists_min_image I p ⟨j,jI⟩
  obtain ⟨iy,yj⟩ := (mem_filter.mp hy).2
  have piy : p i < p y := by
    rcases yj.eq_or_lt with e|e
    · exact e.symm ▸ pij
    exact lt_of_le_of_ne (not_lt.mp (hp i y j iy e pij)) (p.injective.ne iy.ne)
  have yP : y ∈ children p i := by
    refine mem_children.mpr ⟨iy,piy,?_⟩
    intro a ia ay
    exact not_lt.mpr (small a (mem_filter.mpr ⟨mem_univ _,ia,ay.le.trans yj⟩))
  by_contra nq
  have qyi : q y ≤ q i := by
    apply le_trans _ (not_lt.mp nq)
    exact not_lt.mp (fun s => (not_lt.mpr (small _ jI)) ((hs j y ij iy).mpr s))
  have sub : children q i ⊆ children p i := by
    intro z hz
    obtain ⟨iz,qiz,mz⟩ := mem_children.mp hz
    refine mem_children.mpr ⟨iz,piy.trans ((hs y z iy iz).mpr (qyi.trans_lt qiz)),?_⟩
    exact fun a ia az pa => mz a ia az ((hs a z ia iz).mp pa)
  have eq := eq_of_subset_of_card_le sub hd.le
  exact (not_lt.mpr qyi) (mem_children.mp (eq.symm ▸ yP : y ∈ children q i)).2.1

theorem perm_le_of_order (p q : Equiv.Perm α)
    (h : ∀ i j, p i < p j → q i < q j) (a : α) : q a ≤ p a := by
  by_contra! bad
  let S := univ.filter (fun x => p x < q x)
  obtain ⟨i,hi,largest⟩ := exists_max_image S p ⟨a,by simp [S,bad]⟩
  have hiq := (mem_filter.mp hi).2
  obtain ⟨j,e⟩ := p.surjective (q i)
  have pij := hiq.trans_eq e.symm
  have jS : j ∈ S := mem_filter.mpr ⟨mem_univ _,e.trans_lt (h i j pij)⟩
  exact (not_lt.mpr (largest j jS)) pij

theorem perm_of_deg {p q : Equiv.Perm α} (hp : Good p) (hq : Good q)
    (hd : ∀ i, deg p i = deg q i) : p = q := by
  classical
  have ho : ∀ a b, p a < p b ↔ q a < q b := by
    let S := univ.filter (fun i => ∃ j, i < j ∧ ¬(p i < p j ↔ q i < q j))
    have hS : ¬S.Nonempty := by
      intro ne
      let i := S.max' ne
      obtain ⟨j,ij,bad⟩ := (mem_filter.mp (max'_mem S ne)).2
      have fwd : ∀ a b, i < a → a < b → (p a < p b ↔ q a < q b) := by
        intro a b ia ab
        by_contra e
        have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,b,ab,e⟩
        exact ia.not_ge (le_max' S a ha)
      have ht : ∀ a b, i < a → i < b → (p a < p b ↔ q a < q b) := by
        intro a b ia ib
        rcases lt_trichotomy a b with l|l|l
        · exact fwd _ _ ia l
        · simp [l]
        rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq,
            fwd _ _ ib l, p.injective.eq_iff, q.injective.eq_iff]
      exact bad ⟨recover_at hp ij (hd i) ht,
        recover_at hq ij (hd i).symm (fun a b ia ib => (ht a b ia ib).symm)⟩
    have fwd : ∀ a b, a < b → (p a < p b ↔ q a < q b) := by
      intro a b ab
      by_contra e
      exact hS ⟨a,mem_filter.mpr ⟨mem_univ _,b,ab,e⟩⟩
    intro a b
    rcases lt_trichotomy a b with l|l|l
    · exact fwd _ _ l
    · simp [l]
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq,
        fwd _ _ l, p.injective.eq_iff, q.injective.eq_iff]
  exact Equiv.Perm.ext (fun a => le_antisymm
    (perm_le_of_order q p (fun i j => (ho i j).mpr) a)
    (perm_le_of_order p q (fun i j => (ho i j).mp) a))
end Encoding


variable {k : ℕ}
abbrev dual {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k)ᵒᵈ := p

def blueCode (p : Av213 k) : List ℕ := List.ofFn (deg p.1)
def redCode (q : Av132 k) : List ℕ :=
  List.ofFn (fun i : Fin k => deg (dual q.1) (OrderDual.toDual i))

@[simp] theorem len_blue (p : Av213 k) : (blueCode p).length = k := by simp [blueCode]
@[simp] theorem len_red (q : Av132 k) : (redCode q).length = k := by simp [redCode]

theorem blue_mass (p : Av213 k) : (blueCode p).sum ≤ k := by
  rw [blueCode, Fin.sum_ofFn]
  simpa using sum_deg_le p.1

theorem red_mass (q : Av132 k) : (redCode q).sum ≤ k := by
  rw [redCode, Fin.sum_ofFn]
  have h := sum_deg_le (dual q.1)
  rw [← Fintype.sum_equiv OrderDual.toDual _ (deg (dual q.1))
    (fun i : Fin k => show deg (dual q.1) (OrderDual.toDual i) = _ from rfl)] at h
  simpa using h

theorem blueCode_inj : Function.Injective (@blueCode k) := by
  intro p q h
  apply Subtype.ext
  apply perm_of_deg
  · exact fun i j l ij jl il ji => p.2 i j l ij jl trivial trivial trivial ⟨ji,il⟩
  · exact fun i j l ij jl il ji => q.2 i j l ij jl trivial trivial trivial ⟨ji,il⟩
  · exact congrFun (List.ofFn_injective h)

theorem redCode_inj : Function.Injective (@redCode k) := by
  intro p q h
  apply Subtype.ext
  change dual p.1 = dual q.1
  apply perm_of_deg
  · exact fun i j l ij jl il ji => p.2 l j i jl ij trivial trivial trivial ⟨il,ji⟩
  · exact fun i j l ij jl il ji => q.2 l j i jl ij trivial trivial trivial ⟨il,ji⟩
  · exact fun i => congrFun (List.ofFn_injective h) (OrderDual.ofDual i)

end
end StackBound

