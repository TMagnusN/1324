module

public import Av1324C30aLB.TripleSums
public import Av1324C30aLB.TripleCovariance

/-!
# Average gains from inserting a block of trees

A reserved leaf allows us to insert its sibling. Reserving two leaves lets
us insert an arbitrary number of additional neighbors before we populate
the two reserved leaves with their own descendant trees.
-/

@[expose] public section

namespace Av1324C30aLB.Triple
noncomputable section
open Av1324C30aLB.Branched (mass mass_nonneg listSum listSum_succ listSum_nonneg
  listSum_zero children mass_children sum_children clip mass_leaf marker avg avg_cancel)

variable {w d s t a : ℝ} {A : Finset PNode} {f : PlaneForest → ℝ} {M : ℕ}

/-- Average growth when an inserted leaf is replaced by a tree sampled from A. -/
def Populates (d s t w a : ℝ) (A : Finset PNode) : Prop :=
  ∀ g : PNode → ℝ, Growth d s t (fun C => g (.node C)) →
    a * mass w A * g (.node []) ≤ d * ∑ u ∈ A, w^u.size * g u

lemma Populates.first (pop : Populates d s t w a A) (hf : Growth d s t f) (hw : 0 ≤ w) (i : ℕ) :
    a * mass w A * listSum w A i (marker f) ≤ d * listSum w A (i+1) f := by
  rw [listSum_succ]
  exact pop (fun u => listSum w A i (fun T => f (u :: T))) (hf.mean hw A i)

private lemma reserve {v : ℝ} (hw : 0 ≤ w) (i : ℕ)
    (h : ∀ T, v * f T ≤ marker f T) :
    v * listSum w A i f ≤ listSum w A i (marker f) := by
  unfold listSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h T) (pow_nonneg hw _)

lemma Populates.after_two (pop : Populates d s t w a A) (hf : Growth d s t f)
    (hw : 0 ≤ w) (hd : 0 < d) (ha : 0 ≤ a) (i : ℕ) :
    t * (a * mass w A) * listSum w A i (marker (marker f)) ≤
      listSum w A (i+1) (marker (marker f)) := by
  have h := reserve (A := A) (v := t*d) (f := marker (marker f)) hw i
    (fun T => hf.third _ _ (IsLeafThirdAdd.sib [] T))
  have hm : Growth d s t (marker (marker f)) :=
    (hf.cons (.node [])).cons (.node [])
  refine le_of_mul_le_mul_left ?_ hd
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h
    (mul_nonneg ha (mass_nonneg hw A))).trans (pop.first hm hw i))
  ring

lemma Populates.list_many (pop : Populates d s t w a A) (hf : Growth d s t f)
    (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) (k i : ℕ) :
    siblingGain s t k * (a * mass w A)^(k+1) * listSum w A i f ≤
      listSum w A (i+(k+1)) f := by
  let m := a * mass w A
  have hm : 0 ≤ m := mul_nonneg ha (mass_nonneg hw A)
  have h₁ := reserve (A := A) (v := d) (f := f) hw i
    (fun T => hf.leaf _ _ (IsLeafAdd.root [] T))
  cases k with
  | zero =>
    refine le_of_mul_le_mul_left ?_ hd
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₁ hm).trans (pop.first hf hw i))
    simp only [siblingGain, ↓reduceIte, one_mul, m]
    ring
  | succ k =>
    have h₂ := reserve (A := A) (v := s*d) (f := marker f) hw i
      (fun T => hf.sibling _ _ (IsLeafSiblingAdd.sib [] T))
    have h (j : ℕ) : (t*m)^j * (s*d * (d * listSum w A i f)) ≤
        listSum w A (i+j) (marker (marker f)) := by
      induction j with
      | zero =>
        rw [pow_zero, one_mul, Nat.add_zero]
        exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hs hd.le)).trans h₂
      | succ j ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (mul_nonneg ht hm)).trans (pop.after_two hf hw hd ha (i+j))
    have hm₁ : Growth d s t (marker f) := hf.cons (.node [])
    have h₃ := (mul_le_mul_of_nonneg_left (h k) hm).trans (pop.first hm₁ hw (i+k))
    refine le_of_mul_le_mul_left ?_ (mul_pos hd hd)
    calc
      _ = m * (m * ((t*m)^k * (s*d * (d * listSum w A i f)))) := by
        simp only [siblingGain, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, m, mul_pow]
        ring
      _ ≤ m * (d * listSum w A (i+k+1) (marker f)) := mul_le_mul_of_nonneg_left h₃ hm
      _ = d * (m * listSum w A (i+k+1) (marker f)) := by ring
      _ ≤ d * (d * listSum w A (i+k+1+1) f) :=
        mul_le_mul_of_nonneg_left (pop.first hf hw (i+k+1)) hd.le
      _ = _ := by rw [← mul_assoc]; rfl

lemma Populates.avg_many (pop : Populates d s t w a A) (hf : Growth d s t f)
    (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : 0 < mass w A) (ha : 0 ≤ a) (k i : ℕ) :
    siblingGain s t k * a^(k+1) * avg w A f i ≤ avg w A f (i + (k+1)) := by
  refine le_of_mul_le_mul_left ?_ (pow_pos hp (i+(k+1)))
  rw [avg_cancel hp, pow_add (mass w A) i, mul_comm ((mass w A)^i), mul_mul_mul_comm,
    avg_cancel hp, mul_comm _ (siblingGain s t k * a^(k+1)), mul_assoc (siblingGain s t k), ← mul_pow]
  exact pop.list_many hf hw hd hs ht ha k i

def populationRate (s t a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => siblingGain s t k * a^(k+1)

private lemma Populates.by_length (pop : Populates d s t w a A) (hf : Growth d s t f)
    (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) (i : ℕ) :
    populationRate s t a i * (mass w A)^i * f [] ≤ listSum w A i f := by
  cases i with
  | zero => simp [populationRate, listSum_zero]
  | succ k =>
    simpa only [Nat.zero_add, listSum_zero, populationRate, mul_pow, ← mul_assoc] using
      pop.list_many hf hw hd hs ht ha k 0

/-- A scalar condition on the average gain passes through one generation. -/
lemma Populates.step (pop : Populates d s t w a A)
    (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a)
    {a' : ℝ}
    (h : a' * ∑ i ∈ Finset.range (M+1), (mass w A)^i ≤
      d * ∑ i ∈ Finset.range (M+1), populationRate s t a i * (mass w A)^i) :
    Populates d s t w a' (children M A) := by
  intro g hg
  rw [mass_children, sum_children, mul_left_comm a' w, mul_assoc, mul_left_comm d w]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (mul_le_mul_of_nonneg_right h (hg.nonneg [])).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => pop.by_length hg hw hd hs ht ha i) hd.le

/-- The first four terms of the comparison are increasing above `lo`;
    subsequent coefficients are nonnegative. Terms through degree `L+3`
    are retained in the check. -/
structure PopulationBounds (L : ℕ) (lo d s t a a' : ℝ) : Prop where
  slope : 1 ≤ t * a
  two : a' ≤ d * (s * a^2)
  derivative : a' - d * a ≤ 2 * lo * (d * (s * a^2) - a') +
    lo^2 * (d * (s * t * a^3) - a')
  margin : 0 ≤ d - a' + (d * a - a') * lo + (d * (s * a^2) - a') * lo^2 +
    (d * (s * t * a^3) - a') * lo^3 +
    ∑ k ∈ Finset.range L, (d * (s * t^(k+2) * a^(k+4)) - a') * lo^(k+4)

lemma PopulationBounds.compare {L : ℕ} {lo p a' : ℝ}
    (h : PopulationBounds L lo d s t a a') (hM : L + 3 ≤ M)
    (hlo : 0 ≤ lo) (hp : lo ≤ p) (hd : 0 < d) (hs : 0 ≤ s) :
    a' * ∑ i ∈ Finset.range (M+1), p^i ≤
      d * ∑ i ∈ Finset.range (M+1), populationRate s t a i * p^i := by
  have hl : 0 ≤ p := hlo.trans hp
  obtain ⟨m, hm⟩ : ∃ m, M = m + 3 := ⟨M-3, by omega⟩
  subst M
  have hmass (k : ℕ) : 0 ≤ d * (s * t^(k+1) * a^(k+3)) - a' := by
    apply sub_nonneg.mpr
    refine le_trans h.two (mul_le_mul_of_nonneg_left ?_ hd.le)
    have high := le_mul_of_one_le_left (mul_nonneg hs (sq_nonneg a))
      (one_le_pow₀ (n := k+1) h.slope)
    refine high.trans (le_of_eq ?_)
    rw [mul_pow, show k + 3 = (k+1)+2 by omega, pow_add a]
    ring
  have ht := calc
    (∑ k ∈ Finset.range L, (d * (s * t^(k+2) * a^(k+4)) - a') * lo^(k+4))
      ≤ ∑ k ∈ Finset.range L, (d * (s * t^(k+2) * a^(k+4)) - a') * p^(k+4) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hp _) (hmass (k+1))
    _ ≤ ∑ k ∈ Finset.range m, (d * (s * t^(k+2) * a^(k+4)) - a') * p^(k+4) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ => mul_nonneg (hmass (k+1)) (pow_nonneg hl _))
  have h₃ : 0 ≤ d * (s * t * a^3) - a' := by simpa using hmass 0
  have hm0 : (d * a - a') * lo + (d * (s * a^2) - a') * lo^2 +
      (d * (s * t * a^3) - a') * lo^3 ≤
      (d * a - a') * p + (d * (s * a^2) - a') * p^2 + (d * (s * t * a^3) - a') * p^3 := by
    linarith only [mul_le_mul_of_nonneg_right h.derivative (sub_nonneg.mpr hp),
      mul_nonneg (sub_nonneg.mpr h.two) (sq_nonneg (p-lo)),
      mul_nonneg h₃ (mul_nonneg hl (sub_nonneg.mpr (pow_le_pow_left₀ hlo hp 2)))]
  have total : 0 ≤ ∑ i ∈ Finset.range (m+3+1), (d * populationRate s t a i - a') * p^i := by
    have hzero : siblingGain s t 0 = 1 := by simp [siblingGain]
    have hstep (k : ℕ) : siblingGain s t (k+1) = s * t^k := by simp [siblingGain]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [populationRate, hstep, hzero]
    simp only [Nat.add_assoc, Nat.reduceAdd, pow_zero, pow_one, one_mul, mul_one]
    linarith only [h.margin, ht, hm0]
  rw [← sub_nonneg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact total.trans (le_of_eq (Finset.sum_congr rfl (fun i _ => by ring)))

lemma Populates.extend {L : ℕ} {lo a' : ℝ}
    (pop : Populates d s t w a A) (h : PopulationBounds L lo d s t a a')
    (hM : L + 3 ≤ M) (hlo : 0 ≤ lo) (hp : lo ≤ mass w A)
    (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    Populates d s t w a' (children M A) :=
  pop.step hw hd hs ht ha (h.compare hM hlo hp hd hs)

lemma clip_mass_base (M n : ℕ) (hw : 0 ≤ w) :
    w ≤ mass w (clip M n) := by
  cases n with
  | zero => exact le_of_eq (mass_leaf M w).symm
  | succ n =>
    rw [clip, mass_children]
    refine le_mul_of_one_le_right hw ?_
    have h := Finset.single_le_sum (f := fun i => mass w (clip M n)^i)
      (fun i _ => pow_nonneg (mass_nonneg hw _) i)
      (show 0 ∈ Finset.range (M+1) by simp)
    simpa using h

lemma populates_leaf (M : ℕ) (hw : 0 ≤ w) (ha : a ≤ d) :
    Populates d s t w a (clip M 0) := by
  intro g hg
  rw [mass_leaf]
  simp only [clip, Finset.sum_singleton, PNode.size_node, PlaneForest.size_nil,
    Nat.add_zero, pow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hw) (hg.nonneg [])

variable {a' lo lo' : ℝ} {n : ℕ}

/-- A lower bound on the total mass accompanies the population estimate. -/
structure PopulationAt (M n : ℕ) (w d s t lo a : ℝ) : Prop where
  mass_ge : lo ≤ mass w (clip M n)
  pop : Populates d s t w a (clip M n)

lemma PopulationAt.extend {L : ℕ} {w₀ : ℝ}
    (e : PopulationAt M n w d s t lo a)
    (hM : L+3 ≤ M) (h : PopulationBounds L lo d s t a a')
    (hw₀ : 0 ≤ w₀) (hw : w₀ ≤ w) (hlo : 0 ≤ lo)
    (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hm : lo' ≤ w₀ * ∑ i ∈ Finset.range (L+4), lo^i) :
    PopulationAt M (n+1) w d s t lo' a' := by
  have hw' := hw₀.trans hw
  constructor
  · rw [clip, mass_children]
    refine hm.trans (mul_le_mul hw ?_ (Finset.sum_nonneg fun i _ => pow_nonneg hlo i) hw')
    refine (Finset.sum_le_sum (s := Finset.range (L+4))
      (fun i _ => pow_le_pow_left₀ hlo e.mass_ge i)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => pow_nonneg (hlo.trans e.mass_ge) i)
  · exact e.pop.extend h hM hlo e.mass_ge hw' hd hs ht ha

private lemma uniform (hM : 5 ≤ M) (hw : 1251/10000 ≤ w) (n : ℕ) :
    PopulationAt M n w (9964/10000) (10214/10000) (10458/10000) (1251/10000) (9963/10000) := by
  have hw₀ : 0 ≤ w := by linarith
  induction n with
  | zero =>
    exact ⟨hw.trans (clip_mass_base M 0 hw₀), populates_leaf M hw₀ (by norm_num)⟩
  | succ n ih =>
    refine ih.extend (L := 2) hM ?_ ?_ hw ?_ ?_ ?_ ?_ ?_ ?_
    · constructor <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num [Finset.sum_range_succ]

theorem population_three (hM : 5 ≤ M) (hw : 1251/10000 ≤ w) (n : ℕ) :
    PopulationAt M (n+3) w (9964/10000) (10214/10000) (10458/10000) (146/1000) (99639/100000) := by
  have h₁ : PopulationAt M (n+1) w (9964/10000) (10214/10000) (10458/10000) (1425/10000) (9963/10000) := by
    refine (uniform hM hw n).extend (L := 2) hM ?_ ?_ hw ?_ ?_ ?_ ?_ ?_ ?_
    · constructor <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num [Finset.sum_range_succ]
  have h₂ : PopulationAt M (n+2) w (9964/10000) (10214/10000) (10458/10000) (1455/10000) (99637/100000) := by
    refine h₁.extend (L := 2) hM ?_ ?_ hw ?_ ?_ ?_ ?_ ?_ ?_
    · constructor <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num [Finset.sum_range_succ]
  refine h₂.extend (L := 2) hM ?_ ?_ hw ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [Finset.sum_range_succ]
  all_goals norm_num [Finset.sum_range_succ]

theorem populates_deep (hM : 8 ≤ M) (hw : 1251/10000 ≤ w) (n : ℕ) :
    Populates (9964/10000) (10214/10000) (10458/10000) w (99639/100000) (clip M (n+6)) :=
  (population_three (M := M) (by omega) hw (n+3)).pop

end
end Av1324C30aLB.Triple
