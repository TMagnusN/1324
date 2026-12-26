-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.SmallForestCheck

@[expose] public section

namespace Av1324C30aLB

/-- A column of nonnegative certificate data.  All semantic checks below
are made on the extracted integers themselves. -/
structure Column where
  data : ℕ
  deriving Inhabited

def Column.atIndex (c : Column) (n : ℕ) : Int :=
  Int.ofNat ((c.data >>> (128 * n)) &&& 0xffffffffffffffff)

/-- Interval enclosures for successive powers of one ratio. -/
structure BoundsColumn where
  lo : Column
  hi : Column
  deriving Inhabited

def BoundsColumn.atIndex (c : BoundsColumn) (n : ℕ) : Iv :=
  (c.lo.atIndex n, c.hi.atIndex n)

/-- A table of moment bounds, indexed by the size of a forest. -/
abbrev MomentTable := ℕ → List Int

namespace MomentPacking

/-
  The j-th 64-bit data digit occupies the low half of the j-th 128-bit slot.
  A second 64-bit half leaves room for multiplication by a coefficient.  In
  each slot put a bias in the high bit before subtracting the right side.
  Once the checked bounds exclude carries between slots, that bit records
  exactly whether the corresponding inequality holds.
-/

def slots : ℕ := 65
def radix : ℤ := ↑(2 ^ 128 : ℕ)
def bias : ℤ := ↑(2 ^ 127 : ℕ)
def limit : ℤ := ↑(0xffffffffffffffff : ℕ)

def ones : Column := ⟨0x0000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001⟩
def keep : ℕ := ones.data * 0xffffffffffffffff
def flags : ℕ := ones.data * 2^127

lemma layout (j : ℕ) (h : j < slots) :
    ((keep >>> (128*j)) % 2^128 = 0xffffffffffffffff) ∧
    ones.atIndex j = 1 ∧ flags.testBit (128*j + 127) = true := by
  have all : (List.range slots).all (fun i =>
      decide ((keep >>> (128*i)) % 2^128 = 0xffffffffffffffff ∧
        ones.atIndex i = 1 ∧ flags.testBit (128*i + 127) = true)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at all
  exact all j h

def suffix (j : ℕ) (c : Column) : ℤ := ↑((c.data &&& keep) >>> (128*j))

def digit (j : ℕ) (c : Column) : ℤ := c.atIndex j

lemma digit_range (j : ℕ) (c : Column) :
    0 ≤ digit j c ∧ digit j c ≤ limit := by
  unfold digit Column.atIndex limit
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr Nat.and_le_right⟩

lemma split_digit (j : ℕ) (h : j < slots) (c : Column) :
    suffix j c = digit j c + radix * suffix (j+1) c := by
  let z := (c.data &&& keep) >>> (128*j)
  have hd : (↑(z % 2^128 : ℕ) : ℤ) = digit j c := by
    unfold z digit Column.atIndex
    rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, (layout j h).1]
    have hn := Nat.and_mod_two_pow (a := c.data >>> (128*j)) (b := 0xffffffffffffffff)
      (n := 128)
    rw [Nat.mod_eq_of_lt (by decide : 0xffffffffffffffff < 2^128),
        Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right
          (by decide : 0xffffffffffffffff < 2^128))] at hn
    rw [← hn]
    rfl
  have ht : (↑(z / 2^128 : ℕ) : ℤ) = suffix (j+1) c := by
    unfold z suffix
    rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 128]
  have split := congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div z (2^128))
  simp only [Int.natCast_add, Int.natCast_mul, hd, ht] at split
  exact split.symm

lemma bit_lower_bound {n j : ℕ} (h : j < slots)
    (flags_ok : n &&& flags = flags) :
    bias ≤ (↑((n >>> (128*j)) % 2^128 : ℕ) : ℤ) := by
  have high := congrArg (fun x : ℕ => x.testBit (128*j+127)) flags_ok
  simp only [Nat.testBit_and, (layout j h).2.2, Bool.and_true] at high
  have hb : ((n >>> (128*j)) % 2^128).testBit 127 = true := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, high]
    decide
  unfold bias
  exact Int.ofNat_le.mpr (le_of_not_gt fun hlt => by
    rw [Nat.testBit_lt_two_pow hlt] at hb
    exact Bool.false_ne_true hb)

/-- Read a biased sum without allowing a carry between adjacent slots. -/
lemma nonnegative {s d : ℕ → ℤ}
    (step : ∀ i < slots, s i = d i + radix * s (i+1))
    (bounds : ∀ i < slots, 0 ≤ d i ∧ d i < radix)
    (positive : 0 ≤ s 0) (bits : (s 0).toNat &&& flags = flags)
    (j : ℕ) (h : j < slots) : bias ≤ d j := by
  have suffix_ok : ∀ i ≤ j, (↑((s 0).toNat >>> (128*i)) : ℤ) = s i := by
    intro i
    induction i with
    | zero => intro _; simp [Int.toNat_of_nonneg positive]
    | succ i ih =>
      intro hi
      have hi' : i < slots := by omega
      rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 128,
          Int.natCast_ediv, ih (by omega), step i hi']
      change (d i + radix * s (i+1)) / radix = s (i+1)
      rw [Int.add_mul_ediv_left _ _ (by decide : radix ≠ 0),
          Int.ediv_eq_zero_of_lt (bounds i hi').1 (bounds i hi').2, zero_add]
  have bound := bit_lower_bound h bits
  rw [Int.natCast_emod, suffix_ok j le_rfl, step j h] at bound
  change bias ≤ (d j + radix * s (j+1)) % radix at bound
  rwa [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (bounds j h).1 (bounds j h).2] at bound

structure Equation where
  a : List BoundsColumn
  a0 : BoundsColumn
  h : Column
  weights : List (ℕ × ℤ)
  constant : ℤ
  rhs : ℤ

def lhs (e : Equation) (f : Column → ℤ) : ℤ :=
  e.weights.foldl (fun acc p => acc + p.2 * f (e.a.getD p.1 default).lo) (e.constant * S_INT * f ones)

def value (e : Equation) (f : Column → ℤ) : ℤ :=
  lhs e f - (f e.h * S_INT + e.rhs * f e.a0.hi) + bias * f ones

def lhsUpper (e : Equation) : ℤ :=
  e.weights.foldl (fun acc p => acc + p.2 * limit) (e.constant * S_INT)

def check (e : Equation) : Bool :=
  0 ≤ e.constant && 0 ≤ e.rhs &&
  e.weights.all (fun p => 0 ≤ p.2) &&
  lhsUpper e < bias && limit * S_INT + e.rhs * limit ≤ bias &&
  0 ≤ value e (suffix 0) && (value e (suffix 0)).toNat &&& flags == flags

lemma combine (e : Equation) (j : ℕ) (hj : j < slots) :
    value e (suffix j) = value e (digit j) + radix * value e (suffix (j+1)) := by
  have fold : ∀ (ws : List (ℕ × ℤ)) (u v : ℤ),
      ws.foldl (fun acc p => acc + p.2 * suffix j (e.a.getD p.1 default).lo)
        (u + radix * v) =
      ws.foldl (fun acc p => acc + p.2 * digit j (e.a.getD p.1 default).lo) u +
      radix * ws.foldl (fun acc p => acc + p.2 * suffix (j+1) (e.a.getD p.1 default).lo) v := by
    intro ws
    induction ws with
    | nil => intros; rfl
    | cons p ps ih =>
      intro u v
      simp only [List.foldl_cons]
      rw [split_digit j hj, show u + radix * v +
        p.2 * (digit j (e.a.getD p.1 default).lo + radix * suffix (j + 1) (e.a.getD p.1 default).lo) =
          (u + p.2 * digit j (e.a.getD p.1 default).lo) +
          radix * (v + p.2 * suffix (j + 1) (e.a.getD p.1 default).lo) by ring]
      exact ih _ _
  have left : lhs e (suffix j) = lhs e (digit j) + radix * lhs e (suffix (j+1)) := by
    unfold lhs
    rw [split_digit j hj, mul_add, ← mul_assoc, mul_comm _ radix, mul_assoc radix]
    exact fold _ _ _
  unfold value
  rw [left, split_digit j hj e.h, split_digit j hj e.a0.hi, split_digit j hj ones]
  ring

lemma checked_bounds (e : Equation)
    (hc : 0 ≤ e.constant) (hr : 0 ≤ e.rhs) (hw : ∀ p ∈ e.weights, 0 ≤ p.2)
    (hl : lhsUpper e < bias) (hu : limit * S_INT + e.rhs * limit ≤ bias)
    (j : ℕ) (hj : j < slots) :
    0 ≤ value e (digit j) ∧ value e (digit j) < radix := by
  have fold : ∀ (ws : List (ℕ × ℤ)), (∀ p ∈ ws, 0 ≤ p.2) → ∀ u v : ℤ, 0 ≤ u → u ≤ v →
      let out := ws.foldl (fun acc p => acc + p.2 * digit j (e.a.getD p.1 default).lo) u
      0 ≤ out ∧ out ≤ ws.foldl (fun acc p => acc + p.2 * limit) v := by
    intro ws
    induction ws with
    | nil => intro _ u v h1 h2; exact ⟨h1,h2⟩
    | cons p ps ih =>
      intro hp u v h1 h2
      have hn := hp p List.mem_cons_self
      have bound := digit_range j (e.a.getD p.1 default).lo
      exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) _ _
        (add_nonneg h1 (mul_nonneg hn bound.1))
        (add_le_add h2 (mul_le_mul_of_nonneg_left bound.2 hn))
  have unitDigit : digit j ones = 1 := (layout j hj).2.1
  have left : 0 ≤ lhs e (digit j) ∧ lhs e (digit j) ≤ lhsUpper e := by
    unfold lhs lhsUpper
    rw [unitDigit,mul_one]
    exact fold _ hw _ _ (mul_nonneg hc S_INT_pos.le) le_rfl
  have right : 0 ≤ digit j e.h * S_INT + e.rhs * digit j e.a0.hi ∧
      digit j e.h * S_INT + e.rhs * digit j e.a0.hi ≤ bias :=
    ⟨add_nonneg (mul_nonneg (digit_range j _).1 S_INT_pos.le)
          (mul_nonneg hr (digit_range j _).1),
      le_trans (add_le_add (mul_le_mul_of_nonneg_right (digit_range j _).2 S_INT_pos.le)
        (mul_le_mul_of_nonneg_left (digit_range j _).2 hr)) hu⟩
  unfold value
  rw [unitDigit,mul_one]
  have double : radix = 2*bias := by decide
  omega

lemma sound (e : Equation) (h : check e = true) (j : ℕ) (hj : j < slots) :
    e.h.atIndex j * S_INT + e.rhs * e.a0.hi.atIndex j ≤
      e.weights.foldl (fun acc p => acc + p.2 * (e.a.getD p.1 default).lo.atIndex j)
        (e.constant * S_INT) := by
  unfold check at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hc, hr⟩, hw⟩, hl⟩, hu⟩, hpos⟩, hbits⟩
  have bound := nonnegative (s := fun i => value e (suffix i)) (d := fun i => value e (digit i))
    (combine e) (checked_bounds e hc hr hw hl hu) hpos hbits j hj
  unfold value lhs digit at bound
  rw [(layout j hj).2.1, mul_one, mul_one] at bound
  omega

end MomentPacking

end Av1324C30aLB
