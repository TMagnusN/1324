module

public import Av1324C30aLB.DominoGF
public import Av1324C30aLB.MomentBound

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

abbrev Series := ℕ → ENNReal

/-- Multiplication by the formal variable. -/
def shift (a : Series) : Series
  | 0 => 0
  | n + 1 => a n

/-- Multiplication by the linear factor 1 + b v. -/
def boost (b : ENNReal) (a : Series) (n : ℕ) : ENNReal := a n + b * shift a n

theorem boost_eval (b : ENNReal) (a : Series) (v : ℝ) :
    evalS (boost b a) v = (1 + b * ENNReal.ofReal v) * evalS a v := by
  unfold evalS boost
  simp_rw [add_mul, tsum_add]
  have h : (∑' j, b * shift a j * ENNReal.ofReal v ^ j) =
      b * ENNReal.ofReal v * ∑' j, a j * ENNReal.ofReal v ^ j := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [shift, mul_zero, zero_mul, zero_add, pow_succ]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  rw [h, one_mul]

theorem shift_paths (s j k : ℕ) : extPathCount s j k ≤ extPathCount s (j+1) (k+1) := by
  induction s generalizing k with
  | zero => simp [extPathCount]
  | succ s ih =>
    rw [extPathCount, extPathCount]
    split
    · exact Nat.zero_le _
    rw [ite_eq_right (by omega : k+1 ≠ 0), Nat.add_right_comm j 1 s]
    conv_rhs => rw [Finset.sum_range_succ']
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> first | exact ih _ | exact Nat.zero_le _ | omega

theorem shift_weight (q : ℝ) (j k : ℕ) : extWeight q j k ≤ extWeight q (j+1) (k+1) := by
  apply tsum_le_tsum
  intro s
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (shift_paths s j k)) zero_le

theorem boost_R (q : ℝ) (b : ENNReal) (a : Series) (n : ℕ) :
    boost b (R_coeff q a) n ≤ R_coeff q (boost b a) n := by
  have h : shift (R_coeff q a) n ≤ R_coeff q (shift a) n := by
    cases n with
    | zero => exact zero_le
    | succ n =>
      rw [shift]
      unfold R_coeff
      conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp only [shift, zero_mul, zero_add]
      exact tsum_le_tsum fun j => mul_le_mul_of_nonneg_left (shift_weight q j n) zero_le
  unfold boost R_coeff
  simp_rw [add_mul, tsum_add]
  refine add_le_add_right ?_ _
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h zero_le

lemma conv_comm (a c : Series) (n : ℕ) : convENN a c n = convENN c a n := by
  unfold convENN
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show n+1-1=n by omega, show n-(n-i)=i by omega, mul_comm]

theorem boost_conv (b : ENNReal) (a c : Series) (n : ℕ) :
    boost b (convENN a c) n = convENN (boost b a) c n := by
  have h : shift (convENN a c) n = convENN (shift a) c n := by
    cases n with
    | zero => simp [shift, convENN]
    | succ n =>
      rw [shift]
      unfold convENN
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [shift, zero_mul, add_zero, Nat.add_sub_add_right]
  unfold boost
  rw [h]
  unfold convENN
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem boost_conv_right (b : ENNReal) (a c : Series) (n : ℕ) :
    boost b (convENN a c) n = convENN a (boost b c) n := by
  rw [show convENN a c = convENN c a from funext (conv_comm a c), boost_conv, conv_comm]

end
end Av1324C30aLB.Tilt
