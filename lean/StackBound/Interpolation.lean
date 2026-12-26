module
public import Av1324C30aLB.DominoGF

@[expose] public section
namespace StackBound.Interpolation
open Av1324C30aLB
noncomputable section

/-- For the auxiliary endpoint, use just one term of the binomial expansion. -/
lemma choose_bound (k m : ℕ) :
    ((k+m).choose k : ℝ) ≤ (1227/500:ℝ)^k * (1227/727:ℝ)^m := by
  have h : (500:ℝ)^k * 727^m * ((k+m).choose k : ℝ) ≤ (500+727:ℝ)^(k+m) := by
    rw [add_pow]
    have hh := Finset.single_le_sum
      (f := fun i => (500:ℝ)^i * 727^(k+m-i) * ((k+m).choose i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : k < k+m+1))
    simpa only [Nat.add_sub_cancel_left] using hh
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,show (1227:ℝ) = 500 + 727 by norm_num]
  exact h

local notation "R" => ENNReal.ofReal

lemma interleave_bound (T U : PlaneForest) :
    (f T U : ENNReal) ≤ R (1227/500) ^ T.size * R (1227/727) ^ U.size := by
  have h := ENNReal.ofReal_le_ofReal
    ((Nat.cast_le (α := ℝ) |>.mpr (f_le_choose T U)).trans (choose_bound T.size U.size))
  rwa [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)] at h

lemma root_bound {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (hh : q < 1/2)
    (h : t * (1227/727) ≤ q*(1-q)) (i : ℕ) (T : PlaneForest) :
    L_enn t i T ≤ R (1227/500) ^ T.size * R q ^ i := by
  rw [← ENNReal.ofReal_pow hq.le, ← tsum_forest_len_pow_eq hq hh i, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro U
  refine (mul_le_mul_right (interleave_bound T U.val) _).trans ?_
  rw [mul_left_comm,← mul_pow,← ENNReal.ofReal_mul ht]
  exact mul_le_mul_right (pow_le_pow_left (ENNReal.ofReal_le_ofReal h) _) _

lemma M_bound {t q v : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (hh : q < 1/2)
    (h : t * (1227/727) ≤ q*(1-q)) (T : PlaneForest) :
    M_enn t v T ≤ R (1227/500) ^ T.size * (1-R v * R q)⁻¹ := by
  rw [← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  dsimp only
  refine (mul_le_mul_right (root_bound ht hq hh h i T) _).trans ?_
  rw [mul_left_comm,mul_pow]

theorem endpoint {z t q v : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (hq : 0 < q)
    (hh : q < 1/2) (hv : 0 ≤ v) (hvq : v*q < 1)
    (h : t * (1227/727) ≤ q*(1-q)) (hd : z * (1227/500) ≤ rhoDom) :
    Z_enn z t v ≠ ⊤ := by
  let G := (1 - R v * R q)⁻¹
  have hg : G ≠ ⊤ := by
    have lt : R v * R q < 1 := by
      rw [← ENNReal.ofReal_mul hv, ENNReal.ofReal_lt_one]
      exact hvq
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt lt))
  have hD : D_ser 1 qRho ≠ ⊤ := D_ser_ne_top (w := 1/2) (by norm_num)
    le_rfl (by norm_num) le_rfl
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hg) hg) ?_
  rw [D_ser_eq_double_tsum qRho_pos qRho_lt_half (by norm_num : (0:ℝ) ≤ 1),
      qRho_mul_one_sub,ENNReal.ofReal_one,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro a
  dsimp only
  have h₁ := M_bound (v := v) ht hq hh h a.1.mirror
  rw [PlaneForest.size_mirror] at h₁
  have h₂ := M_bound (v := v) ht hq hh h a.2
  rw [one_pow, one_mul]
  refine (mul_le_mul' (mul_le_mul_right h₁ _) h₂).trans ?_
  have hx := pow_le_pow_left (ENNReal.ofReal_le_ofReal hd) (a.1.size+a.2.size)
  rw [ENNReal.ofReal_mul hz,mul_pow,pow_add (R (1227/500))] at hx
  unfold G
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hx _) _) _)
  exact le_of_eq (by ac_rfl)


/-- Two endpoint monomials cover the regions on the two sides of a linear cut. -/
lemma monomial {z t v z₁ t₁ v₁ z₂ t₂ v₂ a b : ℝ}
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hz₁ : z * a^45 ≤ z₁) (ht₁ : t / a^33 ≤ t₁) (hv₁ : v * a^23 ≤ v₁)
    (hz₂ : z / b^45 ≤ z₂) (ht₂ : t * b^33 ≤ t₂) (hv₂ : v / b^23 ≤ v₂)
    (n m k : ℕ) :
    z^n * t^m * v^k ≤ z₁^n * t₁^m * v₁^k + z₂^n * t₂^m * v₂^k := by
  have apos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have bpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hza : 0 ≤ z₁ := le_trans (by positivity) hz₁
  have hta : 0 ≤ t₁ := le_trans (by positivity) ht₁
  have hzb : 0 ≤ z₂ := le_trans (by positivity) hz₂
  have htb : 0 ≤ t₂ := le_trans (by positivity) ht₂
  have h1 : (z*a^45)^n * (t/a^33)^m * (v*a^23)^k ≤ z₁^n * t₁^m * v₁^k := by
    gcongr
  have h2 : (z/b^45)^n * (t*b^33)^m * (v/b^23)^k ≤ z₂^n * t₂^m * v₂^k := by
    gcongr
  refine le_trans ?_ (add_le_add h1 h2)
  rcases le_total (33*m) (45*n+23*k) with hl|hl
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hp := pow_le_pow_right₀ ha hl
    rw [pow_add, pow_mul, pow_mul, pow_mul] at hp
    rw [mul_pow,div_pow,mul_pow]
    field_simp
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hp (show 0 ≤ z^n*t^m*v^k by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hp := pow_le_pow_right₀ hb hl
    rw [pow_add, pow_mul, pow_mul, pow_mul] at hp
    rw [div_pow,mul_pow,div_pow]
    field_simp
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hp (show 0 ≤ z^n*t^m*v^k by positivity)

lemma lift_monomial {z t v z₁ t₁ v₁ z₂ t₂ v₂ : ℝ}
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hz₁ : 0 ≤ z₁) (ht₁ : 0 ≤ t₁) (hv₁ : 0 ≤ v₁)
    (hz₂ : 0 ≤ z₂) (ht₂ : 0 ≤ t₂) (hv₂ : 0 ≤ v₂)
    (h : ∀ n m k : ℕ, z^n * t^m * v^k ≤ z₁^n * t₁^m * v₁^k + z₂^n * t₂^m * v₂^k) :
    Z_enn z t v ≤ Z_enn z₁ t₁ v₁ + Z_enn z₂ t₂ v₂ := by
  unfold Z_enn M_enn L_enn
  simp only [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  rw [← tsum_add]
  apply tsum_le_tsum
  intro p
  dsimp only
  rw [← tsum_add]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← tsum_add]
  apply tsum_le_tsum
  intro y
  dsimp only
  rw [← tsum_add]
  apply tsum_le_tsum
  intro i
  dsimp only
  rw [← tsum_add]
  apply tsum_le_tsum
  intro x
  dsimp only
  have h' := ENNReal.ofReal_le_ofReal
    (h (p.1.size+p.2.size) (x.val.size+y.val.size) (i+j))
  rw [ENNReal.ofReal_add (by positivity) (by positivity)] at h'
  have expand {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (l m k : ℕ) :
      R (a^l*b^m*c^k) = R a^l * R b^m * R c^k := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hb, ENNReal.ofReal_pow hc]
  rw [expand hz ht hv,expand hz₁ ht₁ hv₁,expand hz₂ ht₂ hv₂] at h'
  have e := mul_le_mul_left h' ((f p.1 p.2 : ENNReal) * f p.1.mirror x.val * f p.2 y.val)
  rw [add_mul] at e
  simpa only [pow_add,mul_left_comm,mul_assoc,mul_comm] using e



theorem transfer {z t v z₁ a b : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : z * a^45 ≤ z₁)
    (hf : Z_enn z₁ (t / a^33) (v * a^23) ≠ ⊤)
    (h2 : Z_enn (z / b^45) (t * b^33) (v / b^23) ≠ ⊤) :
    Z_enn z t v ≠ ⊤ := by
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have hz₁ := le_trans (show 0 ≤ z * a^45 by positivity) hc
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,h2⟩) ?_
  exact lift_monomial hz ht hv hz₁ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (monomial hz ht hv ha hb hc le_rfl le_rfl le_rfl le_rfl le_rfl)

end
end StackBound.Interpolation

