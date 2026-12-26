module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Covariance for a truncated geometric law

If a function can decrease on one step but increases across any two, a
negative contribution to covariance can only come from consecutive indices.
The geometric weights let us bound these contributions using larger gaps.
The main result `sibling_covariance_geometric` uses an arbitrary finite number
of sibling growth estimates.
-/

@[expose] public section

namespace Av1324C30aLB
namespace GeometricCovariance

private def Within (r d x : ℝ) : Prop :=
  -r * d ≤ x ∧ x ≤ (1 + r) * d

private lemma Within.complement {r d x : ℝ} (hx : Within r d x) :
    Within r d (d - x) := by
  obtain ⟨h₁, h₂⟩ := hx
  constructor <;> linarith

private lemma product_bound {r u v x y : ℝ}
    (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hx : Within r u x) (hy : Within r v y) :
    -(r * (1 + r)) * (u * v) ≤ x * y := by
  rcases le_total 0 x with hx₀ | hx₀
  · have hn : -r * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hv
    calc
      _ = (1 + r) * u * (-r * v) := by ring
      _ ≤ x * (-r * v) := mul_le_mul_of_nonpos_right hx.2 hn
      _ ≤ x * y := mul_le_mul_of_nonneg_left hy.1 hx₀
  · have hp : 0 ≤ (1 + r) * v := mul_nonneg (by linarith) hv
    calc
      _ = -r * u * ((1 + r) * v) := by ring
      _ ≤ x * ((1 + r) * v) := mul_le_mul_of_nonneg_right hx.1 hp
      _ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hx₀

private lemma increments {a b r : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hr : 0 ≤ r)
    (hsl : (1 - a) * b ≤ a * r * (b - 1))
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hf2 : ∀ i, b * f i ≤ f (i+2)) :
    Within r (f 2 - f 0) (f 1 - f 0) := by
  have hrb := mul_nonneg hr (sub_nonneg.mpr hb)
  have hsl' : 1 - a ≤ r * (b - 1) := by
    linarith only [hsl, mul_le_mul_of_nonneg_right ha1 hrb,
      mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hsl' (hf 0), hf1 0,
      mul_le_mul_of_nonneg_left (hf2 0) hr]
  · have he : (1 - a) * f 2 ≤ a * r * (f 2 - f 0) := by
      refine le_of_mul_le_mul_left (a := b) ?_ (by linarith)
      linarith only [mul_le_mul_of_nonneg_right hsl (hf 2),
        mul_le_mul_of_nonneg_left (hf2 0) (mul_nonneg ha.le hr)]
    refine le_of_mul_le_mul_left ?_ ha
    linarith only [he, hf1 1]

private lemma distant {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hab : 1 ≤ a * b)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hf2 : ∀ i, b * f i ≤ f (i+2)) :
    ∀ j, f 0 ≤ f (j + 2) := by
  have h : ∀ i, f i ≤ f (i+2) := fun i =>
    (le_mul_of_one_le_left (hf i) hb).trans (hf2 i)
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact h 0
  | one =>
    have e := mul_le_mul_of_nonneg_left (hf2 0) ha.le
    linarith only [hf1 2, e, mul_le_mul_of_nonneg_right hab (hf 0)]
  | more j ih _ => exact ih.trans (h (j+2))

private lemma adjacent {p r : ℝ} (hr : 0 ≤ r)
    (hbnd : r * (1 + r) * (1 + p^2) ≤ p)
    {f g : ℕ → ℝ} (hf : f 0 ≤ f 2) (hg : g 0 ≤ g 2)
    (uf : Within r (f 2 - f 0) (f 1 - f 0))
    (ug : Within r (g 2 - g 0) (g 1 - g 0)) :
    0 ≤ (f 1 - f 0) * (g 1 - g 0) + p * ((f 2 - f 0) * (g 2 - g 0)) ∧
    0 ≤ (f 1 - f 0) * (g 1 - g 0) + p * ((f 2 - f 0) * (g 2 - g 0)) +
      p^2 * ((f 2 - f 1) * (g 2 - g 1)) := by
  have u := sub_nonneg.mpr hf
  have v := sub_nonneg.mpr hg
  have hd := mul_nonneg u v
  have h₁ := product_bound hr v uf ug
  have h₂ := product_bound hr v uf.complement ug.complement
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hbnd hd
  have h₄ := mul_nonneg (mul_nonneg (mul_nonneg hr (show 0 ≤ 1 + r by linarith))
    (sq_nonneg p)) hd
  exact ⟨by linarith only [h₁, h₃, h₄],
    by linarith only [h₁, h₃, mul_le_mul_of_nonneg_left h₂ (sq_nonneg p)]⟩

private noncomputable def moment (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, p^i * f i

private lemma shift (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    moment p (n + 1) f = f 0 + p * moment p n (fun i => f (i+1)) := by
  unfold moment
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm (f 0)]
  simp only [pow_succ', mul_assoc, pow_zero, one_mul]

private noncomputable def cov (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :=
  moment p n (fun _ => 1) * moment p n (fun i => f i * g i) -
    moment p n f * moment p n g

private lemma cov_step (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    cov p (n+1) f g =
      p^2 * cov p n (fun i => f (i+1)) (fun i => g (i+1)) +
      p * moment p n (fun i => (f (i+1) - f 0) * (g (i+1) - g 0)) := by
  have h : moment p n (fun i => (f (i+1) - f 0) * (g (i+1) - g 0)) =
      moment p n (fun i => f (i+1) * g (i+1)) -
      f 0 * moment p n (fun i => g (i+1)) -
      g 0 * moment p n (fun i => f (i+1)) +
      (f 0 * g 0) * moment p n (fun _ => 1) := by
    unfold moment
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold cov
  rw [h]
  simp only [shift]
  ring

private lemma fringe {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : 2 ≤ n) {f g : ℕ → ℝ}
    (hf : ∀ i, f 0 ≤ f (i+2)) (hg : ∀ i, g 0 ≤ g (i+2))
    (h : 0 ≤ (f 1 - f 0) * (g 1 - g 0) + p * ((f 2 - f 0) * (g 2 - g 0))) :
    0 ≤ moment p n (fun i => (f (i+1) - f 0) * (g (i+1) - g 0)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, Nat.add_comm 2, shift, shift]
  have ht : 0 ≤ moment p k (fun i => (f (i+1+1+1) - f 0) * (g (i+1+1+1) - g 0)) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (pow_nonneg hp i)
      (mul_nonneg (sub_nonneg.mpr (hf (i+1))) (sub_nonneg.mpr (hg (i+1))))
  linarith only [h, mul_nonneg (sq_nonneg p) ht]

private lemma cov_nonneg {M : ℕ} {p a b r : ℝ} (hM : 2 ≤ M)
    (hp : 0 ≤ p) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hab : 1 ≤ a * b)
    (hr : 0 ≤ r) (hsl : (1 - a) * b ≤ a * r * (b - 1))
    (hbnd : r * (1 + r) * (1 + p^2) ≤ p)
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hg1 : ∀ i, a * g i ≤ g (i+1))
    (hf2 : ∀ i, b * f i ≤ f (i+2)) (hg2 : ∀ i, b * g i ≤ g (i+2)) :
    0 ≤ cov p (M+1) f g := by
  induction M, hM using Nat.le_induction generalizing f g with
  | base =>
    have h := adjacent hr hbnd (distant ha hb hab f hf hf1 hf2 0)
      (distant ha hb hab g hg hg1 hg2 0) (increments ha ha1 hb hr hsl f hf hf1 hf2)
      (increments ha ha1 hb hr hsl g hg hg1 hg2)
    refine le_trans (mul_nonneg hp h.2) (le_of_eq ?_)
    norm_num [cov, moment, Finset.sum_range_succ]
    ring
  | succ n hn ih =>
    have hf' := distant ha hb hab f hf hf1 hf2
    have hg' := distant ha hb hab g hg hg1 hg2
    have h := adjacent hr hbnd (hf' 0) (hg' 0) (increments ha ha1 hb hr hsl f hf hf1 hf2)
      (increments ha ha1 hb hr hsl g hg hg1 hg2)
    rw [cov_step]
    refine add_nonneg (mul_nonneg (sq_nonneg p) ?_)
      (mul_nonneg hp (fringe hp (Nat.le_succ_of_le hn) hf' hg' h.1))
    exact ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i => hf (i+1)) (fun i => hg (i+1))
      (fun i => hf1 (i+1)) (fun i => hg1 (i+1)) (fun i => hf2 (i+1)) (fun i => hg2 (i+1))

end GeometricCovariance

/-- Weighted covariance with possibly negative first differences. The slope bound
`hsl` controls either adjacent increment by the increment across both steps.
The remaining geometric mass estimate is `hbnd`. -/
theorem sibling_covariance_of_growth {M : ℕ} {p a b r : ℝ} (hM : 2 ≤ M)
    (hp : 0 ≤ p) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hab : 1 ≤ a * b)
    (hr : 0 ≤ r) (hsl : (1 - a) * b ≤ a * r * (b - 1))
    (hbnd : r * (1 + r) * (1 + p^2) ≤ p)
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hg1 : ∀ i, a * g i ≤ g (i+1))
    (hf2 : ∀ i, b * f i ≤ f (i+2)) (hg2 : ∀ i, b * g i ≤ g (i+2)) :
    (∑ i ∈ Finset.range (M+1), p^i * f i) * (∑ i ∈ Finset.range (M+1), p^i * g i) ≤
      (∑ i ∈ Finset.range (M+1), p^i) * (∑ i ∈ Finset.range (M+1), p^i * (f i * g i)) := by
  have h := GeometricCovariance.cov_nonneg hM hp ha ha1 hb hab hr hsl hbnd
    f g hf hg hf1 hg1 hf2 hg2
  simpa only [GeometricCovariance.cov, GeometricCovariance.moment, mul_one, sub_nonneg] using h

theorem sibling_covariance {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : 3/25 ≤ p) (hp' : p ≤ 3/20)
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf1 : ∀ i, 4993/5000 * f i ≤ f (i+1)) (hg1 : ∀ i, 4993/5000 * g i ≤ g (i+1))
    (hf2 : ∀ i, 127/125 * f i ≤ f (i+2)) (hg2 : ∀ i, 127/125 * g i ≤ g (i+2)) :
    (∑ i ∈ Finset.range (M+1), p^i * f i) * (∑ i ∈ Finset.range (M+1), p^i * g i) ≤
      (∑ i ∈ Finset.range (M+1), p^i) * (∑ i ∈ Finset.range (M+1), p^i * (f i * g i)) := by
  refine sibling_covariance_of_growth (r := 1/10) hM (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ f g hf hg hf1 hg1 hf2 hg2
  nlinarith

namespace GeometricCovariance

private lemma two_at_front {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p)
    (f : ℕ → ℝ) (ht : ∀ i, 0 ≤ f (i+2)) :
    f 0 + p * f 1 ≤ moment p n f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, Nat.add_comm 2, shift, shift]
  have h : 0 ≤ moment p k (fun i => f (i+1+1)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hp i) (ht i)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hp h)) hp)

private lemma three_at_front {n : ℕ} {p : ℝ} (hn : 3 ≤ n) (hp : 0 ≤ p)
    (f : ℕ → ℝ) (ht : ∀ i, 0 ≤ f (i+3)) :
    f 0 + p * f 1 + p^2 * f 2 ≤ moment p n f := by
  cases n with
  | zero => omega
  | succ n =>
    rw [shift]
    have h := two_at_front (Nat.le_of_succ_le_succ hn) hp (fun i => f (i+1)) ht
    linarith only [mul_le_mul_of_nonneg_left h hp]

/-- Each suffix can incur a covariance deficit only from its first two terms.
    We pay for that deficit out of the gap across the preceding index. -/
private lemma suffix {M : ℕ} {p a b r : ℝ} (hM : 2 ≤ M)
    (hp : 0 ≤ p) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hab : 1 ≤ a*b)
    (hr : 0 ≤ r) (hsl : (1-a)*b ≤ a*r*(b-1)) (hrp : p*(r*(1+r)) ≤ 1)
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hg1 : ∀ i, a * g i ≤ g (i+1))
    (hf2 : ∀ i, b * f i ≤ f (i+2)) (hg2 : ∀ i, b * g i ≤ g (i+2)) :
    -p * (r*(1+r)) * ((f 2 - f 0) * (g 2 - g 0)) ≤
      cov p M (fun i => f (i+1)) (fun i => g (i+1)) := by
  have backward (x y : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
      (hx1 : ∀ i, a * x i ≤ x (i+1)) (hy1 : ∀ i, a * y i ≤ y (i+1))
      (hx2 : ∀ i, b * x i ≤ x (i+2)) (hy2 : ∀ i, b * y i ≤ y (i+2)) :
      -(r*(1+r)) * ((x 2 - x 0) * (y 2 - y 0)) ≤ (x 2 - x 1) * (y 2 - y 1) := by
    have u := increments ha ha1 hb hr hsl x hx hx1 hx2
    have v := increments ha ha1 hb hr hsl y hy hy1 hy2
    have h := product_bound hr (sub_nonneg.mpr (distant ha hb hab y hy hy1 hy2 0))
      u.complement v.complement
    rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
  induction M, hM using Nat.le_induction generalizing f g with
  | base =>
    have e : cov p 2 (fun i => f (i+1)) (fun i => g (i+1)) =
        p * ((f 2 - f 1) * (g 2 - g 1)) := by
      norm_num [cov, moment, Finset.sum_range_succ]
      ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left (backward f g hf hg hf1 hg1 hf2 hg2) hp]
  | succ n hn ih =>
    rw [cov_step]
    have hfx := distant ha hb hab (fun i => f (i+1))
      (fun i => hf (i+1)) (fun i => hf1 (i+1)) (fun i => hf2 (i+1))
    have hgx := distant ha hb hab (fun i => g (i+1))
      (fun i => hg (i+1)) (fun i => hg1 (i+1)) (fun i => hg2 (i+1))
    have hrest := two_at_front hn hp
      (fun i => (f (i+1+1) - f 1) * (g (i+1+1) - g 1))
      (fun i => mul_nonneg (sub_nonneg.mpr (hfx (i+1))) (sub_nonneg.mpr (hgx (i+1))))
    have step := ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i => hf (i+1)) (fun i => hg (i+1)) (fun i => hf1 (i+1)) (fun i => hg1 (i+1))
      (fun i => hf2 (i+1)) (fun i => hg2 (i+1))
    have gap := mul_nonneg (sub_nonneg.mpr (hfx 0)) (sub_nonneg.mpr (hgx 0))
    linarith only [mul_le_mul_of_nonneg_left step (sq_nonneg p),
      mul_le_mul_of_nonneg_left (backward f g hf hg hf1 hg1 hf2 hg2) hp,
      mul_le_mul_of_nonneg_left hrest hp,
      mul_le_mul_of_nonneg_right hrp (mul_nonneg (sq_nonneg p) gap)]

private lemma gap_product {x y x' y' b a : ℝ}
    (hx : 0 ≤ x) (hb : 1 ≤ b) (hu : b * x ≤ x') (hv : y ≤ y')
    (hw : a ≤ y') :
    (b - 1) * x * (a - y) ≤ (x' - x) * (y' - y) := by
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hw le_rfl)
    (mul_nonneg (sub_nonneg.mpr hb) hx)) ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (sub_nonneg.mpr hv)

/-- The second and third increments together pay for a decrease of `f`
    against an increase of `g` at the first step. -/
private lemma forward {a b c u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hS : 1-a ≤ u*(b-1)*a + v*(c-1)*b)
    (hT : 0 ≤ u*(b-1)*(a-1) + v*(c-1)*(b-1))
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hg1 : ∀ i, a * g i ≤ g (i+1))
    (hf2 : ∀ i, b * f i ≤ f (i+2)) (hg2 : ∀ i, b * g i ≤ g (i+2))
    (hf3 : ∀ i, c * f i ≤ f (i+3)) (hg3 : ∀ i, c * g i ≤ g (i+3)) (hg' : g 0 ≤ g 1) :
    0 ≤ (f 1 - f 0) * (g 1 - g 0) + u * ((f 2 - f 0) * (g 2 - g 0)) +
      v * ((f 3 - f 0) * (g 3 - g 0)) := by
  have h₂ := gap_product (hf 0) hb (hf2 0)
    ((le_mul_of_one_le_left (hg 0) hb).trans (hg2 0)) (hg1 1)
  have h₃ := gap_product (hf 0) hc (hf3 0)
    ((le_mul_of_one_le_left (hg 0) hc).trans (hg3 0)) (hg2 1)
  linarith only [mul_le_mul_of_nonneg_right (hf1 0) (sub_nonneg.mpr hg'),
    mul_le_mul_of_nonneg_left h₂ hu, mul_le_mul_of_nonneg_left h₃ hv,
    mul_le_mul_of_nonneg_right hS (mul_nonneg (hf 0) (sub_nonneg.mpr hg')),
    mul_nonneg hT (mul_nonneg (hf 0) (hg 0))]

private lemma pair_front {a b c u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hS : 1-a ≤ u*(b-1)*a + v*(c-1)*b)
    (hT : 0 ≤ u*(b-1)*(a-1) + v*(c-1)*(b-1))
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hg1 : ∀ i, a * g i ≤ g (i+1))
    (hf2 : ∀ i, b * f i ≤ f (i+2)) (hg2 : ∀ i, b * g i ≤ g (i+2))
    (hf3 : ∀ i, c * f i ≤ f (i+3)) (hg3 : ∀ i, c * g i ≤ g (i+3)) :
    0 ≤ (f 1 - f 0) * (g 1 - g 0) + u * ((f 2 - f 0) * (g 2 - g 0)) +
      v * ((f 3 - f 0) * (g 3 - g 0)) := by
  rcases le_total (g 0) (g 1) with upg | dng
  · exact forward hu hv hb hc hS hT f g hf hg hf1 hg1 hf2 hg2 hf3 hg3 upg
  rcases le_total (f 0) (f 1) with upf | dnf
  · rw [mul_comm (f 1 - f 0), mul_comm (f 2 - f 0), mul_comm (f 3 - f 0)]
    exact forward hu hv hb hc hS hT g f hg hf hg1 hf1 hg2 hf2 hg3 hf3 upf
  have h₁ := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr dnf) (sub_nonpos.mpr dng)
  have h₂ := mul_nonneg (sub_nonneg.mpr ((le_mul_of_one_le_left (hf 0) hb).trans (hf2 0)))
    (sub_nonneg.mpr ((le_mul_of_one_le_left (hg 0) hb).trans (hg2 0)))
  have h₃ := mul_nonneg (sub_nonneg.mpr ((le_mul_of_one_le_left (hf 0) hc).trans (hf3 0)))
    (sub_nonneg.mpr ((le_mul_of_one_le_left (hg 0) hc).trans (hg3 0)))
  exact add_nonneg (add_nonneg h₁ (mul_nonneg hu h₂)) (mul_nonneg hv h₃)

end GeometricCovariance
open GeometricCovariance

/-- Three-step version. The factors in `hS` and `hT` account for all
    possible negative adjacent covariance terms in a geometric tail. -/
theorem sibling_covariance_of_three {M : ℕ} {p lo hi a b c r : ℝ}
    (hM : 3 ≤ M) (hl : 0 ≤ lo) (hp : lo ≤ p) (hp' : p ≤ hi)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : 1 ≤ a*b)
    (hr : 0 ≤ r) (hsl : (1-a)*b ≤ a*r*(b-1)) (hrp : hi*(r*(1+r)) ≤ 1)
    (hS : 1-a ≤ lo*(1-hi*(r*(1+r)))*(b-1)*a + lo^2*(c-1)*b)
    (hT : 0 ≤ lo*(1-hi*(r*(1+r)))*(b-1)*(a-1) + lo^2*(c-1)*(b-1))
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf1 : ∀ i, a * f i ≤ f (i+1)) (hg1 : ∀ i, a * g i ≤ g (i+1))
    (hf2 : ∀ i, b * f i ≤ f (i+2)) (hg2 : ∀ i, b * g i ≤ g (i+2))
    (hf3 : ∀ i, c * f i ≤ f (i+3)) (hg3 : ∀ i, c * g i ≤ g (i+3)) :
    (∑ i ∈ Finset.range (M+1), p^i * f i) * (∑ i ∈ Finset.range (M+1), p^i * g i) ≤
      (∑ i ∈ Finset.range (M+1), p^i) * (∑ i ∈ Finset.range (M+1), p^i * (f i * g i)) := by
  have hp0 := hl.trans hp
  have hr0 : 0 ≤ r*(1+r) := mul_nonneg hr (by linarith)
  have hpd := mul_le_mul_of_nonneg_right hp' hr0
  have hgap2 := mul_le_mul hp (sub_le_sub (le_refl 1) hpd) (sub_nonneg.mpr hrp) hp0
  have hgap3 := pow_le_pow_left₀ hl hp 2
  have hs := suffix (M := M) (by omega) hp0 ha ha1 hb hab hr hsl (hpd.trans hrp)
    f g hf hg hf1 hg1 hf2 hg2
  have hfx := distant ha hb hab f hf hf1 hf2
  have hgx := distant ha hb hab g hg hg1 hg2
  have hrest := three_at_front hM hp0
    (fun i => (f (i+1) - f 0) * (g (i+1) - g 0))
    (fun i => mul_nonneg (sub_nonneg.mpr (hfx (i+2))) (sub_nonneg.mpr (hgx (i+2))))
  have hfront := pair_front (mul_nonneg hl (sub_nonneg.mpr hrp)) (sq_nonneg lo)
    hb hc hS hT f g hf hg hf1 hg1 hf2 hg2 hf3 hg3
  have h₂ := mul_nonneg (sub_nonneg.mpr (hfx 0)) (sub_nonneg.mpr (hgx 0))
  have h₃ := mul_nonneg (sub_nonneg.mpr (hfx 1)) (sub_nonneg.mpr (hgx 1))
  have h : 0 ≤ cov p (M+1) f g := by
    rw [cov_step]
    have lhs : 0 ≤ moment p M (fun i => (f (i+1) - f 0) * (g (i+1) - g 0)) -
        p^2 * (r*(1+r)) * ((f 2 - f 0) * (g 2 - g 0)) := by
      linarith only [hfront, hrest, mul_le_mul_of_nonneg_right hgap2 h₂,
        mul_le_mul_of_nonneg_right hgap3 h₃]
    linarith only [mul_nonneg hp0 lhs, mul_le_mul_of_nonneg_left hs (sq_nonneg p)]
  simpa only [cov, moment, mul_one, sub_nonneg] using h

/-- Lower bounds on the weights of the gaps of lengths two and above.
    The first weight is reduced to account for the possible covariance
    loss on the suffix. -/
noncomputable def siblingWeight (lo hi r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then lo * (1 - hi * (r * (1 + r))) else lo ^ (k+1)

namespace GeometricCovariance

private lemma weight_nonneg {lo hi r : ℝ} (hl : 0 ≤ lo)
    (hrp : hi * (r * (1 + r)) ≤ 1) (k : ℕ) : 0 ≤ siblingWeight lo hi r k := by
  unfold siblingWeight
  split
  · exact mul_nonneg hl (sub_nonneg.mpr hrp)
  · exact pow_nonneg hl _

private lemma moment_front {L M : ℕ} {p lo hi r : ℝ}
    (hL : 1 ≤ L) (hM : L+1 ≤ M)
    (hl : 0 ≤ lo) (hp : lo ≤ p) (hp' : p ≤ hi) (hr : 0 ≤ r)
    (hrp : hi * (r * (1 + r)) ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f (k+1)) :
    f 0 + ∑ k ∈ Finset.range L, siblingWeight lo hi r k * f (k+1) ≤
    moment p M f - p^2 * (r*(1+r)) * f 1 := by
  have hp0 := hl.trans hp
  have hu := sub_le_sub (le_refl 1) (mul_le_mul_of_nonneg_right hp'
    (mul_nonneg hr (show 0 ≤ 1 + r by linarith)))
  have hfront := mul_le_mul_of_nonneg_right
    (mul_le_mul hp hu (sub_nonneg.mpr hrp) hp0) (hf 0)
  obtain ⟨l, hl'⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨m, hm'⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  subst L M
  have ht : (∑ k ∈ Finset.range l, lo^(k+1+1) * f (k+1+1)) ≤
      p^2 * moment p m (fun k => f (k+1+1)) := by
    unfold moment
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show l ≤ m by omega)) (fun k _ _ =>
        mul_nonneg (sq_nonneg p) (mul_nonneg (pow_nonneg hp0 k) (hf (k+1)))))
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_assoc, ← pow_add, Nat.add_comm 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hp _) (hf (k+1))
  rw [shift, shift, Finset.sum_range_succ']
  simp only [siblingWeight, Nat.succ_ne_zero, ↓reduceIte]
  linarith only [hfront, ht]

private lemma gap_floor {a s : ℝ} (hs : 1 ≤ s*a) (hb : 1 ≤ s*a^2) (k : ℕ) :
    1 ≤ s^(k+1) * a^(k+2) := by
  have h : 1 ≤ (s*a)^k := one_le_pow₀ hs
  rw [show s^(k+1) * a^(k+2) = (s*a)^k * (s*a^2) by
    rw [mul_pow, pow_add s, pow_add a]; ring]
  exact one_le_mul_of_one_le_of_one_le h hb

private lemma initial {L : ℕ} {a s : ℝ} {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hs : 1 ≤ s*a) (hb : 1 ≤ s*a^2)
    (hS : 1-a ≤ ∑ k ∈ Finset.range L, w k * (s^(k+1)*a^(k+2)-1) * (s^k*a^(k+1)))
    (hT : 0 ≤ ∑ k ∈ Finset.range L, w k * (s^(k+1)*a^(k+2)-1) * (s^k*a^(k+1)-1))
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfN : ∀ k i, s^k*a^(k+1)*f i ≤ f (i+(k+1)))
    (hgN : ∀ k i, s^k*a^(k+1)*g i ≤ g (i+(k+1)))
    (hg' : g 0 ≤ g 1) :
    0 ≤ (f 1 - f 0) * (g 1 - g 0) +
      ∑ k ∈ Finset.range L, w k * ((f (k+2) - f 0) * (g (k+2) - g 0)) := by
  let coef (k : ℕ) := w k * (s^(k+1)*a^(k+2)-1)
  let u (k : ℕ) := s^k * a^(k+1)
  have hgap :
      (∑ k ∈ Finset.range L, coef k * u k) * (f 0 * (g 1 - g 0)) +
      (∑ k ∈ Finset.range L, coef k * (u k - 1)) * (f 0 * g 0) ≤
      ∑ k ∈ Finset.range L, w k * ((f (k+2) - f 0) * (g (k+2) - g 0)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    have f0 : s^(k+1)*a^(k+2)*f 0 ≤ f (k+2) := by simpa using hfN (k+1) 0
    have g0 : s^(k+1)*a^(k+2)*g 0 ≤ g (k+2) := by simpa using hgN (k+1) 0
    have g1 : s^k*a^(k+1)*g 1 ≤ g (k+2) := by simpa only [Nat.add_comm 1] using hgN k 1
    have h := gap_floor hs hb k
    have h' := gap_product (hf 0) h f0 ((le_mul_of_one_le_left (hg 0) h).trans g0) g1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h' (hw k))
    unfold coef u
    ring
  have hb₁ : a * f 0 ≤ f 1 := by simpa using hfN 0 0
  have hxx : (1-a) * (f 0 * (g 1 - g 0)) ≤
      ∑ k ∈ Finset.range L, w k * ((f (k+2) - f 0) * (g (k+2) - g 0)) := by
    exact le_trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right hS (mul_nonneg (hf 0) (sub_nonneg.mpr hg')))
      (mul_nonneg hT (mul_nonneg (hf 0) (hg 0)))) hgap
  linarith only [hxx, mul_le_mul_of_nonneg_right hb₁ (sub_nonneg.mpr hg')]

end GeometricCovariance

/-- A finite number of successive sibling gains suffices for positive
    covariance. The inequalities `hS` and `hT` are finite scalar tests,
    independent of the functions and the total truncation length. -/
theorem sibling_covariance_geometric {L M : ℕ} {p lo hi a s r : ℝ}
    (hL : 1 ≤ L) (hM : L+1 ≤ M)
    (hl : 0 ≤ lo) (hp : lo ≤ p) (hp' : p ≤ hi)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : 1 ≤ s*a) (hb : 1 ≤ s*a^2) (hab : 1 ≤ a*(s*a^2))
    (hr : 0 ≤ r) (hsl : (1-a)*(s*a^2) ≤ a*r*(s*a^2-1)) (hrp : hi*(r*(1+r)) ≤ 1)
    (hS : 1-a ≤ ∑ k ∈ Finset.range L, siblingWeight lo hi r k * (s^(k+1)*a^(k+2)-1) * (s^k*a^(k+1)))
    (hT : 0 ≤ ∑ k ∈ Finset.range L, siblingWeight lo hi r k * (s^(k+1)*a^(k+2)-1) * (s^k*a^(k+1)-1))
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfN : ∀ k i, s^k*a^(k+1)*f i ≤ f (i+(k+1)))
    (hgN : ∀ k i, s^k*a^(k+1)*g i ≤ g (i+(k+1))) :
    (∑ i ∈ Finset.range (M+1), p^i * f i) * (∑ i ∈ Finset.range (M+1), p^i * g i) ≤
      (∑ i ∈ Finset.range (M+1), p^i) * (∑ i ∈ Finset.range (M+1), p^i * (f i * g i)) := by
  have hp0 := hl.trans hp
  have hpd := mul_le_mul_of_nonneg_right hp' (mul_nonneg hr (show 0 ≤ 1+r by linarith))
  have stepf : ∀ i, a * f i ≤ f (i+1) := by simpa using hfN 0
  have stepg : ∀ i, a * g i ≤ g (i+1) := by simpa using hgN 0
  have htail := suffix (M := M) (by omega) hp0 ha ha1 hb hab hr hsl (hpd.trans hrp)
    f g hf hg stepf stepg (by simpa using hfN 1) (by simpa using hgN 1)
  have hdist (k : ℕ) : 0 ≤ (f (k+2)-f 0)*(g (k+2)-g 0) := by
    have h := gap_floor hs hb k
    have f0 : s^(k+1)*a^(k+2)*f 0 ≤ f (k+2) := by simpa using hfN (k+1) 0
    have g0 : s^(k+1)*a^(k+2)*g 0 ≤ g (k+2) := by simpa using hgN (k+1) 0
    exact mul_nonneg (sub_nonneg.mpr ((le_mul_of_one_le_left (hf 0) h).trans f0))
      (sub_nonneg.mpr ((le_mul_of_one_le_left (hg 0) h).trans g0))
  have hrest := moment_front hL hM hl hp hp' hr hrp
    (fun i => (f (i+1)-f 0)*(g (i+1)-g 0)) hdist
  have hw := weight_nonneg hl hrp
  have hlower : 0 ≤ (f 1 - f 0) * (g 1 - g 0) +
      ∑ k ∈ Finset.range L, siblingWeight lo hi r k * ((f (k+2) - f 0) * (g (k+2) - g 0)) := by
    rcases le_total (g 0) (g 1) with upg | dng
    · exact initial hw hs hb hS hT f g hf hg hfN hgN upg
    rcases le_total (f 0) (f 1) with upf | dnf
    · simpa only [mul_comm (g 1 - g 0), mul_comm (g (_ + 2) - g 0)] using
        initial hw hs hb hS hT g f hg hf hgN hfN upf
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr dnf) (sub_nonpos.mpr dng))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hdist k))
  have h : 0 ≤ cov p (M+1) f g := by
    rw [cov_step]
    linarith only [mul_nonneg hp0 (hlower.trans hrest),
      mul_le_mul_of_nonneg_left htail (sq_nonneg p)]
  simpa only [cov, moment, mul_one, sub_nonneg] using h

end Av1324C30aLB
