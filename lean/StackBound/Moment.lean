module

public import StackBound.Rational

@[expose] public section

namespace StackBound
open Av1324C30aUB Finset Verified
noncomputable section

variable {M : Machine} {p : Potential} {num div : ℕ} {ι : Type}

structure Batch (M : Machine) (n l : ℕ) (I : Finset ι) (f : ι → Cell)
    (g : Group) : Prop where
  inj : Set.InjOn f ↑I
  valid : fits M g
  code : ∀ i ∈ I, state M (f i) = g
  size : ∀ i ∈ I, len (f i) = l
  mass : ∀ i ∈ I, load (f i) ≤ n

lemma fits_state (hm : M.valid) (w : Cell) : fits M (state M w) :=
  ⟨Machine.code_lt hm _ _,Machine.code_lt hm _ _⟩

lemma fits_pick {g : Group} (h : fits M g) (b : Bool) : pick b g < M.size b := by
  cases b
  · exact h.2
  · exact h.1

lemma fits_put {g : Group} (h : fits M g) {b : Bool} {k : ℕ} (hk : k < M.size b) :
    fits M (put b k g) := by
  cases b
  · exact ⟨h.1,hk⟩
  · exact ⟨hk,h.2⟩

def key (M : Machine) (b : Bool) (w : Cell) : ℕ × ℕ :=
  (head b w,pick b (state M (tail b w)))

def subsetFor (M : Machine) (I : Finset ι) (f : ι → Cell) (b : Bool) (d k : ℕ) :=
  (I.filter (fun i => pick b (f i) ≠ [])).filter (fun i => key M b (f i) = (d,k))

lemma mem_sub {I : Finset ι} {f : ι → Cell} {b : Bool} {d k : ℕ} {i : ι}
    (h : i ∈ subsetFor M I f b d k) : i ∈ I ∧ pick b (f i) ≠ [] ∧
      head b (f i) = d ∧ pick b (state M (tail b (f i))) = k := by
  simpa only [subsetFor,mem_filter,key,Prod.mk.injEq,and_assoc] using h

lemma sub_batch {I : Finset ι} {f : ι → Cell} {n l : ℕ} {g : Group}
    (h : Batch M n (l+1) I f g) (b : Bool) (d k : ℕ) (hk : k < M.size b) :
    Batch M n l (subsetFor M I f b d k) (fun i => tail b (f i)) (put b k g) := by
  refine ⟨?_,fits_put h.valid hk,?_,?_,?_⟩
  · intro i hi j hj eq
    obtain ⟨hi,ni,di,_⟩ := mem_sub hi
    obtain ⟨hj,nj,dj,_⟩ := mem_sub hj
    apply h.inj hi hj
    change tail b (f i) = tail b (f j) at eq
    have ei := (decompose ni).1
    have ej := (decompose nj).1
    rw [di,eq] at ei
    rw [dj] at ej
    exact ei.symm.trans ej
  · intro i hi
    obtain ⟨hi,ni,_,ki⟩ := mem_sub hi
    exact (code_step (h.code i hi) ni).1.trans (by rw [ki])
  · intro i hi
    obtain ⟨hi,ni,_⟩ := mem_sub hi
    exact Nat.succ.inj ((decompose ni).2.1.symm.trans (h.size i hi))
  · intro i hi
    obtain ⟨hi,ni,_⟩ := mem_sub hi
    exact le_trans (Nat.le_add_right _ _) ((decompose ni).2.2.1.symm.le.trans (h.mass i hi))

def Induct (M : Machine) (n l : ℕ) (p : Potential) (X : ℝ) (ι : Type) : Prop :=
  ∀ (I : Finset ι) (f : ι → Cell) (g : Group) (s : ℕ), s < M.states →
    Batch M n l I f g →
      (∑ i ∈ I, cost M l s (f i)) ≤ (p s g.1 g.2 : ℝ) * X

lemma sub_bound {I : Finset ι} {f : ι → Cell} {n l : ℕ} {g : Group}
    {X : ℝ} (h : Batch M n (l+1) I f g) (ih : Induct M n l p X ι)
    (s : ℕ) (b : Bool) (d k : ℕ) (hk : k < M.size b) :
    (∑ i ∈ subsetFor M I f b d k, expense M l s b (f i)) ≤
      letter d * ((if M.step b s d < M.states ∧ M.cons b d k = pick b g
        then (p (M.step b s d) (put b k g).1 (put b k g).2 : ℝ) else 0) * X) := by
  by_cases ha : M.step b s d < M.states ∧ M.cons b d k = pick b g
  · rw [ite_eq_left ha]
    have ht := ih _ _ _ _ ha.1 (sub_batch h b d k hk)
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (letter_pos d).le)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨_,ni,di,_⟩ := mem_sub hi
    rw [expense_cons ni,di,ite_eq_left ha.1]
  · rw [ite_eq_right ha,zero_mul,mul_zero]
    refine le_of_eq (sum_eq_zero fun i hi => ?_)
    obtain ⟨hi,ni,di,ki⟩ := mem_sub hi
    have e := (code_step (h.code i hi) ni).2
    rw [di,ki] at e
    rw [expense_cons ni,di,ite_eq_right (fun ok => ha ⟨ok,e⟩)]

theorem side_bound {I : Finset ι} {f : ι → Cell} {n l : ℕ} {g : Group}
    {X : ℝ} (hm : M.valid) (hx : 0 ≤ X)
    (h : Batch M n (l+1) I f g) (ih : Induct M n l p X ι) (s : ℕ) (b : Bool) :
    (∑ i ∈ I, expense M l s b (f i)) ≤ M.eval p b s g * X := by
  let J := I.filter fun i => pick b (f i) ≠ []
  have rest_zero : (∑ i ∈ I, expense M l s b (f i)) = ∑ i ∈ J, expense M l s b (f i) := by
    symm
    refine sum_subset (filter_subset _ _) fun i _ hi => ?_
    by_cases e : pick b (f i) = []
    · simp [expense,branch,e]
    · exact False.elim (hi (mem_filter.mpr ⟨by assumption,e⟩))
  let D := range (M.cap+(n+1))
  have cover (i) (hi : i ∈ J) : key M b (f i) ∈ D ×ˢ range (M.size b) := by
    obtain ⟨hi,ni⟩ := mem_filter.mp hi
    have hi' := h.mass i hi
    have he := (decompose ni).2.2.1
    exact mem_product.mpr ⟨mem_range.mpr (show head b (f i) < _ by omega),
      mem_range.mpr (fits_pick (fits_state hm _) _)⟩
  rw [rest_zero, ← sum_fiberwise_of_maps_to (g := fun i => key M b (f i)) cover, sum_product]
  apply le_trans _ (mul_le_mul_of_nonneg_right (M.cap_bound (n+1) p b s g.1 g.2) hx)
  rw [sum_mul]
  apply sum_le_sum
  intro d _
  rw [M.part_real p b s d g, mul_assoc,sum_mul,mul_sum]
  exact sum_le_sum (fun k hk => sub_bound h ih s b d k (mem_range.mp hk))


lemma empty_cell {w : Cell} (h : len w = 0) : w = ([],[]) := by
  simp only [len,Nat.add_eq_zero_iff,List.length_eq_zero_iff] at h
  exact Prod.ext h.1 h.2

theorem Verified.bound (hv : Verified M p num div) (n l : ℕ) :
    Induct M n l p ((num / (div : ℝ))^l) ι := by
  induction l with
  | zero =>
    intro I f g s hs h
    have h1 : I.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact h.inj hi hj ((empty_cell (h.size i hi)).trans (empty_cell (h.size j hj)).symm)
    rw [pow_zero,mul_one]
    refine le_trans ?_ (hv.p_pos hs h.valid)
    have eq (i) (hi : i ∈ I) : cost M 0 s (f i) = 1 := by
      rw [empty_cell (h.size i hi)]
      simp [cost,wt,load,len,Machine.paths]
    rw [sum_congr rfl eq, sum_const, nsmul_eq_mul,mul_one]
    exact_mod_cast h1
  | succ l ih =>
    intro I f g s hs h
    have hx : 0 ≤ (num / (div : ℝ))^l := by positivity
    have gap := hv.stepBound hs h.valid hx
    rw [pow_succ']
    exact combine M l s I f (side_bound hv.hm hx h ih s true)
      (side_bound hv.hm hx h ih s false) gap.1 gap.2

def groups (M : Machine) := range (M.size true) ×ˢ range (M.size false)

lemma in_groups {g : Group} : g ∈ groups M ↔ fits M g := by
  simp [groups,fits]

def mass0 (M : Machine) (p : Potential) : ℝ :=
  ∑ g ∈ groups M, (p 0 g.1 g.2 : ℝ)

theorem Verified.all_n (hv : Verified M p num div) (n : ℕ) :
    (Fintype.card (Av1324 n) : ℝ) ≤ mass0 M p * (num / (div : ℝ))^n := by
  apply (count_le_cost hv.hm n).trans
  have cov (i : Cells n) (_ : i ∈ univ) : state M (encode i) ∈ groups M :=
    in_groups.mpr (fits_state hv.hm _)
  rw [← sum_fiberwise_of_maps_to (g := fun i => state M (encode i)) cov, mass0, sum_mul]
  apply sum_le_sum
  intro g hg
  exact hv.bound n n _ encode g 0 (Machine.valid_parts hv.hm).1
    ⟨(encode_injective n).injOn,in_groups.mp hg,
      fun _ hi => (mem_filter.mp hi).2,
      fun i _ => encoded_len i,fun i _ => encoded_load i⟩

theorem Verified.target (hv : Verified M p num div) :
    TargetBound (num / (div : ℝ)) := by
  refine ⟨mass0 M p,?_,hv.all_n⟩
  have h := hv.all_n 0
  rw [pow_zero,mul_one] at h
  have empty : Av1324 0 := ⟨Equiv.refl _,fun i => Fin.elim0 i⟩
  have hn : 0 < Fintype.card (Av1324 0) := Fintype.card_pos_iff.mpr ⟨empty⟩
  exact lt_of_lt_of_le (by exact_mod_cast hn) h

end
end StackBound

