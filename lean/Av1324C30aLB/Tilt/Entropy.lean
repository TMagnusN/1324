module

public import Av1324C30aLB.Tilt.States
public import Av1324C30aLB.Tilt.Weight

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section
open scoped Classical

/-- A uniform gain whenever the ratio of paired connector weights is at least 1.052. -/
def bonus : ℝ := 2/3125

theorem bonus_pos : 0 < bonus := by norm_num [bonus]

lemma paired_bonus : bonus ≤ Real.log (513/500) + Real.log (513/526) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((513/500:ℝ)*(513/526))⁻¹)
  rw [Real.log_inv, Real.log_mul (by norm_num) (by norm_num)] at h
  unfold bonus
  linarith only [h]

lemma paired_exp (a b : ℝ) (h : Real.log (263/250) + a ≤ b) :
    Real.exp (a + Real.log (513/500)) + Real.exp (b + Real.log (513/526)) ≤
      Real.exp a + Real.exp b := by
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_log (by norm_num)] at h'
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
  linarith only [h']

variable {n : ℕ} {V : PlaneForest}

def adjustment (i : ℕ) (x : State n V) : ℝ :=
  if Low i x then Real.log (513/500)
  else if High i x then Real.log (513/526)
  else 0

lemma Partnered.increment {i : ℕ} {x y : State n V} (h : Partnered i x y) :
    adjustment i x = Real.log (513/500) ∧ adjustment i y = Real.log (513/526) := by
  have g : ¬ Low i y := fun a => not_high a h.high
  simp [adjustment,h.low,g,h.high]

lemma adjustment_sum (i : ℕ) :
    ∑ x : State n V, bonus * mark (suffix x.1.1 i) ≤ ∑ x : State n V, adjustment i x := by
  apply sum_pair_le i
  · intro x y h
    rw [h.increment.1,h.increment.2,h.1.targets.1,h.1.targets.2.1]
    have hp : pair ≠ chain := by intro e; contradiction
    simpa only [mark, hp, ↓reduceIte, mul_one, mul_zero,add_zero] using
      (show bonus * mark chain + bonus * mark pair ≤ Real.log (513/500) + Real.log (513/526)
        by simpa [mark,hp] using paired_bonus)
  · intro x hx hy
    unfold adjustment
    rw [ite_eq_right hx,ite_eq_right hy]
    unfold mark
    rw [ite_eq_right (show suffix x.1.1 i ≠ chain from hx),mul_zero]

theorem exp_sum_decreases (F : State n V → ℝ)
    (gap : ∀ i x y, Partnered i x y → Real.log (263/250) + F x ≤ F y)
    (s : Finset ℕ) :
    ∑ x, Real.exp (F x + ∑ j ∈ s, adjustment j x) ≤ ∑ x, Real.exp (F x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    refine le_trans (sum_pair_le i _ _ ?_ ?_) ih
    · intro x y h
      have eq : ∑ j ∈ s, adjustment j x = ∑ j ∈ s, adjustment j y := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ i := by rintro rfl; contradiction
        rcases h.others hne with ⟨a,b⟩
        simp only [adjustment,a,b]
      rw [Finset.sum_insert ni, Finset.sum_insert ni,h.increment.1,h.increment.2,
        add_comm (Real.log _),add_comm (Real.log _),← add_assoc,← add_assoc]
      apply paired_exp
      rw [eq,← add_assoc]
      exact add_le_add_left (gap i x y h) _
    · intro x hx hy
      have e : adjustment i x = 0 := by simp [adjustment,hx,hy]
      rw [Finset.sum_insert ni,e,zero_add]

theorem entropy (F : State n V → ℝ)
    (gap : ∀ i x y, Partnered i x y → Real.log (263/250) + F x ≤ F y) :
    ∑ x, (F x + bonus * countRightSib chain x.1.1) ≤ ∑ x, Real.exp (F x) := by
  have h : ∑ x : State n V, bonus * countRightSib chain x.1.1 ≤
      ∑ x : State n V, ∑ i ∈ Finset.range n, adjustment i x := by
    calc
      _ ≤ ∑ x : State n V, bonus * slots x.1.1 :=
        Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (count_le_slots _) bonus_pos.le
      _ = ∑ i ∈ Finset.range n, ∑ x : State n V, bonus * mark (suffix x.1.1 i) := by
        rw [Finset.sum_comm (s:=Finset.range n)]
        apply Finset.sum_congr rfl
        intro x _
        rw [slots,x.1.2,Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range n, ∑ x : State n V, adjustment i x :=
        Finset.sum_le_sum fun i _ => adjustment_sum i
      _ = _ := Finset.sum_comm
  refine le_trans ?_ (exp_sum_decreases F gap (Finset.range n))
  apply le_trans _ (Finset.sum_le_sum fun x _ =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_le_add_right h _

end
end Av1324C30aLB.Tilt
