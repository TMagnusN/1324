module

public import Av1324C30aLB.Tilt.Free
public import Av1324C30aLB.Tilt.Count
public import Av1324C30aLB.StaircaseWeight

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section
open scoped Classical

/-- Fix the red forest and the size of the blue forest. -/
abbrev State (n : ℕ) (V : PlaneForest) := Σ T : ForestOfSize n, AdmWord T.1 V

variable {n : ℕ} {V : PlaneForest}

lemma state_ext {x y : State n V} (ht : x.1.1 = y.1.1) (hw : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨⟨T,hT⟩,⟨w,hw'⟩⟩
  rcases y with ⟨⟨U,hU⟩,⟨v,hv⟩⟩
  dsimp only at ht hw
  subst U; subst v
  rfl

def Low (i : ℕ) (x : State n V) : Prop := suffix x.1.1 i = chain

def High (i : ℕ) (x : State n V) : Prop := suffix x.1.1 i = pair ∧ Free V x.2.1 i

lemma not_high {x : State n V} {i : ℕ} (h : Low i x) : ¬ High i x := by
  intro h'
  have : pair = chain := h'.1.symm.trans h
  contradiction

def Partnered (i : ℕ) (x y : State n V) : Prop := Turn i x.1.1 y.1.1 ∧ x.2.1 = y.2.1

lemma Partnered.low {i : ℕ} {x y : State n V} (h : Partnered i x y) : Low i x := h.1.targets.1

lemma Partnered.high {i : ℕ} {x y : State n V} (h : Partnered i x y) : High i y := by
  refine ⟨h.1.targets.2.1,?_⟩
  rw [← h.2]
  exact ((h.1.admissible V x.2.1).mp x.2.2).2

lemma Partnered.others {i j : ℕ} {x y : State n V} (h : Partnered i x y) (hne : j ≠ i) :
    (Low j x ↔ Low j y) ∧ (High j x ↔ High j y) := by
  refine ⟨h.1.suffix_iff hne chain rfl, ?_⟩
  unfold High
  rw [h.1.suffix_iff hne pair rfl,h.2]

def up (i : ℕ) (x : State n V) (hl : Low i x) : State n V :=
  let turn := turn_of_chain hl
  ⟨⟨put pair x.1.1 i,turn.size.trans x.1.2⟩,x.2.1,
    ((turn.admissible V x.2.1).mp x.2.2).1⟩

def down (i : ℕ) (x : State n V) (hh : High i x) : State n V :=
  let turn := turn_of_pair hh.1
  ⟨⟨put chain x.1.1 i,turn.size.symm.trans x.1.2⟩,x.2.1,
    (turn.admissible V x.2.1).mpr ⟨x.2.2,hh.2⟩⟩

def toggle (i : ℕ) (x : State n V) : State n V :=
  if h : Low i x then up i x h
  else if g : High i x then down i x g
  else x

lemma toggle_low {i : ℕ} {x : State n V} (h : Low i x) : Partnered i x (toggle i x) := by
  rw [toggle, dite_eq_left h]
  exact ⟨turn_of_chain h,rfl⟩

lemma toggle_high {i : ℕ} {x : State n V} (h : High i x) : Partnered i (toggle i x) x := by
  have hl : ¬ Low i x := fun g => not_high g h
  rw [toggle, dite_eq_right hl, dite_eq_left h]
  exact ⟨turn_of_pair h.1,rfl⟩

lemma toggle_involutive (i : ℕ) : Function.Involutive (toggle (n:=n) (V:=V) i) := by
  intro x
  by_cases hl : Low i x
  · have h := toggle_low hl
    have g := toggle_high h.high
    exact state_ext (g.1.targets.2.2.2.symm.trans h.1.targets.2.2.2) (g.2.trans h.2.symm)
  by_cases hh : High i x
  · have h := toggle_high hh
    have g := toggle_low h.low
    exact state_ext (g.1.targets.2.2.1.symm.trans h.1.targets.2.2.1) (g.2.symm.trans h.2)
  have he : toggle i x = x := by rw [toggle,dite_eq_right hl,dite_eq_right hh]
  rw [he,he]

theorem sum_toggle (i : ℕ) (F : State n V → ℝ) :
    ∑ x, F (toggle i x) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.ofBijective _ (toggle_involutive i).bijective) F

theorem sum_pair_le (i : ℕ) (F G : State n V → ℝ)
    (paired : ∀ x y, Partnered i x y → F x + F y ≤ G x + G y)
    (isolated : ∀ x, ¬ Low i x → ¬ High i x → F x ≤ G x) :
    ∑ x, F x ≤ ∑ x, G x := by
  have each : ∀ x : State n V, F x + F (toggle i x) ≤ G x + G (toggle i x) := by
    intro x
    by_cases hl : Low i x
    · exact paired _ _ (toggle_low hl)
    by_cases hh : High i x
    · rw [add_comm,add_comm (G x)]
      exact paired _ _ (toggle_high hh)
    have he : toggle i x = x := by rw [toggle,dite_eq_right hl,dite_eq_right hh]
    rw [he]
    exact add_le_add (isolated _ hl hh) (isolated _ hl hh)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => each x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_toggle, sum_toggle] at h
  linarith

end
end Av1324C30aLB.Tilt
