module

public import Av1324C30aLB.ManySiblings
public import Av1324C30aLB.ForestSupport
public import Av1324C30aLB.PathLimit

@[expose] public section

namespace Av1324C30aLB.Branched
noncomputable section

variable {w d s a p q : ℝ} {M : ℕ} {A : Finset PNode} {f g : PlaneForest → ℝ}

def GeometricTest (M : ℕ) (p a s : ℝ) : Prop :=
  ∀ f g : ℕ → ℝ, (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
    (∀ k i : ℕ, s^k * a^(k+1) * f i ≤ f (i + (k+1))) →
    (∀ k i : ℕ, s^k * a^(k+1) * g i ≤ g (i + (k+1))) →
    (∑ i ∈ Finset.range (M+1), p^i * f i) * (∑ i ∈ Finset.range (M+1), p^i * g i) ≤
      (∑ i ∈ Finset.range (M+1), p^i) * (∑ i ∈ Finset.range (M+1), p^i * (f i * g i))

lemma Associated.mix_many (hA : Associated d s w A) (hw : 0 ≤ w) (hd : 0 < d)
    (hs : 0 ≤ s) (hp : 0 < mass w A)
    (ha : 0 < a) (had : a * mass w A ≤ mass (w * d) A)
    (htest : GeometricTest M (mass w A) a s)
    (hf : Growth d s f) (hg : Growth d s g) :
    (∑ i ∈ Finset.range (M+1), listSum w A i f) *
      (∑ i ∈ Finset.range (M+1), listSum w A i g) ≤
    (∑ i ∈ Finset.range (M+1), (mass w A)^i) *
      ∑ i ∈ Finset.range (M+1), listSum w A i (fun T => f T * g T) := by
  have h := htest
    (avg w A f) (avg w A g) (hf.avg_nonneg hw A) (hg.avg_nonneg hw A)
    (hf.avg_many hw hd hs hp ha.le had) (hg.avg_many hw hd hs hp ha.le had)
  simp only [avg_cancel hp] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => pow_nonneg hp.le _))
  apply Finset.sum_le_sum
  intro n _
  refine le_of_mul_le_mul_left ?_ (pow_pos hp n)
  rw [← mul_assoc, mul_mul_mul_comm, avg_cancel hp, avg_cancel hp]
  exact hA.list hw n hf hg

lemma Associated.children_many (hA : Associated d s w A) (hw : 0 ≤ w) (hd : 0 < d)
    (hs : 0 ≤ s) (hp : 0 < mass w A)
    (ha : 0 < a) (had : a * mass w A ≤ mass (w * d) A)
    (htest : GeometricTest M (mass w A) a s) :
    Associated d s w (children M A) := by
  intro f g hf hg
  rw [sum_children, sum_children, sum_children, mass_children, mul_mul_mul_comm,
    mul_mul_mul_comm w _ w]
  exact mul_le_mul_of_nonneg_left
    (hA.mix_many hw hd hs hp ha had htest hf hg) (mul_nonneg hw hw)

lemma clip_mass_cubic (hM : 3 ≤ M) (n : ℕ) (hw : 0 ≤ w)
    (hlo : w ≤ mass w (clip M n)) :
    w * (1 + w + w^2 + w^3) ≤ mass w (clip M (n + 1)) := by
  rw [clip, mass_children]
  apply mul_le_mul_of_nonneg_left _ hw
  calc
    _ = ∑ i ∈ Finset.range 4, w^i := by norm_num [Finset.sum_range_succ]
    _ ≤ ∑ i ∈ Finset.range 4, mass w (clip M n)^i :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hw hlo _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ => pow_nonneg (hw.trans hlo) i)

lemma clip_associated (hq₀ : 0 < q) (hq₁ : q < 1 / 2)
    (hw : w = q * (1 - q)) (ha : 0 < a) (had : a ≤ d) (hd : d ≤ 1)
    (hs : 0 ≤ s) (hr : a * (1 - a * q) ≤ d * (1 - q))
    (hM : 3 ≤ M) (htest₀ : GeometricTest M w d s)
    (htest : ∀ p, w * (1 + w + w^2 + w^3) ≤ p → p ≤ q → GeometricTest M p a s)
    (n : ℕ) : Associated d s w (clip M n) := by
  have hw₀ : 0 < w := by rw [hw]; exact mul_pos hq₀ (by linarith)
  have hd₀ := ha.trans_le had
  induction n with
  | zero =>
    intro f g _ _
    simp only [clip, Finset.sum_singleton, mass]
    exact le_of_eq (by ring)
  | succ n ih =>
    have hm := clip_mass hq₀ hq₁ hw M n
    have hp := hw₀.trans_le hm.1
    rw [clip]
    cases n with
    | zero =>
      apply ih.children_many hw₀.le hd₀ hs hp hd₀
      · rw [mass_leaf, mass_leaf, mul_comm]
      · rw [mass_leaf]; exact htest₀
    | succ n =>
      have h₀ := (clip_mass hq₀ hq₁ hw M n).1
      exact ih.children_many hw₀.le hd₀ hs hp ha (clip_tilt hq₀ hq₁ hw ha had hd hr M (n+1))
        (htest _ (clip_mass_cubic hM n hw₀.le h₀) hm.2)

lemma geotest_three {L U r : ℝ} (hM : 3 ≤ M)
    (hl : 0 ≤ L) (hp : L ≤ p) (hp' : p ≤ U)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ s * a^2) (hc : 1 ≤ s^2 * a^3)
    (hab : 1 ≤ a * (s * a^2))
    (hr : 0 ≤ r) (hsl : (1 - a) * (s * a^2) ≤ a * r * (s * a^2 - 1))
    (hrp : U * (r * (1 + r)) ≤ 1)
    (hS : 1 - a ≤ L * (1 - U * (r * (1 + r))) * (s * a^2 - 1) * a +
      L^2 * (s^2 * a^3 - 1) * (s * a^2))
    (hT : 0 ≤ L * (1 - U * (r * (1 + r))) * (s * a^2 - 1) * (a - 1) +
      L^2 * (s^2 * a^3 - 1) * (s * a^2 - 1)) :
    GeometricTest M p a s := by
  intro f g hf hg hfN hgN
  exact sibling_covariance_of_three hM hl hp hp' ha ha1 hb hc hab hr hsl hrp hS hT f g hf hg
    (by simpa using hfN 0) (by simpa using hgN 0)
    (by simpa using hfN 1) (by simpa using hgN 1)
    (hfN 2) (hgN 2)

/-- Universal association of the normalized two-cell kernel. -/
theorem strong_association {q : ℝ} (hlo : 146/1000 ≤ q) (hhi : q ≤ 147/1000)
    (M n : ℕ) (hM : 3 ≤ M) :
    Associated (99776/100000) (10204/10000) (q * (1 - q)) (clip M n) := by
  have hx : 12468/100000 ≤ q * (1 - q) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi), hlo]
  have hy : q * (1 - q) ≤ 147/1000 := by nlinarith
  refine clip_associated (a := 997294/1000000) (q := q) (by linarith) (by linarith) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hM ?_ ?_ n
  · linarith only [hhi]
  · apply geotest_three (r := 1/5) hM _ hx hy <;> norm_num
  · intro p hp hpq
    have hm : 1424/10000 ≤ p := by
      refine le_trans ?_ hp
      have he : 1424/10000 ≤ (12468/100000 : ℝ) * (1 + 12468/100000 +
          (12468/100000)^2 + (12468/100000)^3) := by norm_num
      have hqx : 0 ≤ q * (1 - q) := by linarith
      exact he.trans (mul_le_mul hx (add_le_add
        (add_le_add (add_le_add le_rfl hx) (pow_le_pow_left₀ (by norm_num) hx 2))
        (pow_le_pow_left₀ (by norm_num) hx 3)) (by norm_num) hqx)
    apply geotest_three (r := 1/5) hM _ hm (hpq.trans hhi) <;> norm_num

end
end Av1324C30aLB.Branched

namespace Av1324C30aLB


theorem sibling_gw_chain {z θ qhat : ℝ} (hθ : 0 < θ)
    (hR : ∀ A T U, IsLeafAdd T U → (99776/100000) * θ * H z A T ≤ H z A U)
    (hL : ∀ T U B, IsLeafAdd T U → (99776/100000) * θ * H z T B ≤ H z U B)
    (hsR : ∀ A T U, IsLeafSiblingAdd T U → (10204/10000) * (99776/100000) * θ * H z A T ≤ H z A U)
    (hsL : ∀ T U B, IsLeafSiblingAdd T U → (10204/10000) * (99776/100000) * θ * H z T B ≤ H z U B)
    (hlo : 146/1000 ≤ qhat) (hhi : qhat ≤ 147/1000) :
    GWChain z θ qhat := by
  have hq₀ : 0 < qhat := by linarith
  have hq₁ : qhat < 1 / 2 := by linarith
  have hf := Branched.finite_of_H hq₀ hq₁ (Branched.strong_association hlo hhi)
    hθ hR hL hsR hsL
  exact hf.chain hθ hq₀ hq₁

end Av1324C30aLB
