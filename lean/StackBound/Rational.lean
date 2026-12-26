module

public import StackBound.Branch
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace StackBound
open Finset
noncomputable section

theorem accum_sum (n : ℕ) (f : ℕ → ℕ) : accum n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,sum_range_succ]

lemma letter_sum (n : ℕ) : ∑ i ∈ range n, (2/3:ℝ)^i ≤ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    linarith

namespace Machine
variable (M : Machine)

lemma den_pos : 0 < (M.den : ℝ) := by unfold den; positivity

lemma scaled (d : ℕ) (h : d ≤ M.cap) :
    (M.den : ℝ) * letter d = 3 * 2^d * (3:ℝ)^(M.cap-d) := by
  unfold den letter
  push_cast
  rw [div_pow,show (3:ℝ)^M.cap = 3^d * 3^(M.cap-d) by
    rw [← pow_add, Nat.add_sub_of_le h]]
  field_simp

lemma cap_bound (B : ℕ) (p : Potential) (b : Bool) (s i j : ℕ) :
    (∑ d ∈ range (M.cap+B), letter d * (M.part p b s i j (min d M.cap) : ℝ)) ≤
      (M.total p b s i j : ℝ) / M.den := by
  apply (le_div_iff₀' M.den_pos).mpr
  rw [sum_range_add, mul_add, mul_sum, mul_sum, total, accum_sum, sum_range_succ]
  push_cast
  apply add_le_add
  · apply sum_le_sum
    intro d hd
    have lt := mem_range.mp hd
    rw [min_eq_left lt.le, ← mul_assoc,scaled _ _ lt.le,coeff,ite_eq_left lt]
    push_cast
    exact le_rfl
  · simp only [min_eq_right (Nat.le_add_right M.cap _)]
    have e (d : ℕ) : (M.den : ℝ) * (letter (M.cap+d) * (M.part p b s i j M.cap : ℝ)) =
        (3 * 2^M.cap * (M.part p b s i j M.cap : ℝ)) * (2/3:ℝ)^d := by
      have ll : letter (M.cap+d) = letter M.cap * (2/3:ℝ)^d := by
        unfold letter
        rw [pow_add,mul_assoc]
      rw [ll,← mul_assoc,← mul_assoc,scaled _ _ le_rfl,Nat.sub_self,pow_zero]
      ring
    simp_rw [e]
    rw [← mul_sum,coeff,ite_eq_right (lt_irrefl _)]
    push_cast
    refine (mul_le_mul_of_nonneg_left (letter_sum B) (by positivity)).trans ?_
    exact le_of_eq (by ring)

def eval (p : Potential) (b : Bool) (s : ℕ) (g : Group) : ℝ :=
  M.total p b s g.1 g.2 / (M.den : ℝ)

lemma part_real (p : Potential) (b : Bool) (s d : ℕ) (g : Group) :
    (M.part p b s g.1 g.2 (min d M.cap) : ℝ) =
      ∑ k ∈ range (M.size b),
        if M.step b s d < M.states ∧ M.cons b d k = pick b g
        then (p (M.step b s d) (put b k g).1 (put b k g).2 : ℝ) else 0 := by
  unfold part step cons
  dsimp only
  split
  · rename_i ht
    rw [accum_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    cases b <;> simp [ht,pick,put]
  · rename_i ht
    simp [ht]

end Machine


lemma unscale {a b v num div den : ℕ} (hd : 0 < div) (he : 0 < (den : ℝ))
    (hg : div*a + div*b < num*den*v)
    (hs : 4*(div*a)*(div*b) < (num*den*v-(div*a+div*b))^2)
    {X : ℝ} (hx : 0 ≤ X) :
    let A := (a : ℝ) / den * X
    let B := (b : ℝ) / den * X
    let W := (v : ℝ) * (num / (div : ℝ) * X)
    A + B ≤ W ∧ 4*A*B ≤ (W-(A+B))^2 := by
  have hd' : 0 < (div : ℝ) := by exact_mod_cast hd
  let f := X / ((div : ℝ) * den)
  have hf : 0 ≤ f := by unfold f; positivity
  have ea : (a : ℝ) / den * X = ↑(div*a) * f := by
    unfold f
    push_cast
    field_simp
  have eb : (b : ℝ) / den * X = ↑(div*b) * f := by
    unfold f
    push_cast
    field_simp
  have ev : (v : ℝ) * (num / (div : ℝ) * X) = ↑(num*den*v) * f := by
    unfold f
    push_cast
    field_simp
  dsimp only
  rw [ea,eb,ev,← add_mul,← Nat.cast_add]
  constructor
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg.le) hf
  · rw [← sub_mul,← Nat.cast_sub hg.le,mul_pow]
    have h := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr hs.le) (sq_nonneg f)
    rw [Nat.cast_pow] at h
    refine le_trans ?_ h
    push_cast
    exact le_of_eq (by ring)

structure Verified (M : Machine) (p : Potential) (num div : ℕ) : Prop where
  hm : M.valid
  hn : 0 < num
  hd : 0 < div
  checked : (List.range M.states).all (M.checkState p num div)

namespace Verified
variable {M : Machine} {p : Potential} {num div : ℕ}

def fits (M : Machine) (g : Group) := g.1 < M.size true ∧ g.2 < M.size false

lemma rowOK (hv : Verified M p num div) {s : ℕ} {g : Group} (hs : s < M.states)
    (hg : fits M g) : M.row p num div s g.1 g.2 := by
  have h := hv.checked
  simp only [Machine.checkState,List.all_eq_true,List.mem_range] at h
  exact h _ hs _ hg.1 _ hg.2

lemma p_pos (hv : Verified M p num div) {s : ℕ} {g : Group} (hs : s < M.states)
    (hg : fits M g) : 1 ≤ (p s g.1 g.2 : ℝ) := by
  have h := hv.rowOK hs hg
  simp only [Machine.row,Bool.and_eq_true,decide_eq_true_eq] at h
  exact_mod_cast Nat.succ_le_of_lt h.1.1

lemma stepBound (hv : Verified M p num div) {s : ℕ} {g : Group}
    (hs : s < M.states) (hg : fits M g) {X : ℝ} (hx : 0 ≤ X) :
    let A := M.eval p true s g * X
    let B := M.eval p false s g * X
    let W := (p s g.1 g.2 : ℝ) * (num / (div : ℝ) * X)
    A + B ≤ W ∧ 4*A*B ≤ (W-(A+B))^2 := by
  have h := hv.rowOK hs hg
  simp only [Machine.row,Bool.and_eq_true,decide_eq_true_eq] at h
  exact unscale hv.hd M.den_pos h.1.2 h.2 hx

end Verified
end
end StackBound

