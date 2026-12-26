module

public import Av1324C30aLB.TripleTree
public import Av1324C30aLB.TriplePopulation

@[expose] public section

namespace Av1324C30aLB.Triple
noncomputable section

open Av1324C30aLB.Branched (mass mass_nonneg listSum listSum_succ listSum_nonneg listSum_zero
  listSum_const children mass_children sum_children clip mass_leaf clip_mass marker avg avg_cancel
  forests mass_four common_tilt support support_sum support_weight support_mem clip_mem tree_size_bound)

variable {w d s τ a q z θ : ℝ} {A : Finset PNode} {f g : PlaneForest → ℝ} {m M : ℕ}

lemma Projected.mix (hA : Projected d s τ w A m) (pop : Populates d s τ w a A)
    (hw : 0 ≤ w) (hd : 0 < d) (hs : 1 ≤ s) (hτ : s ≤ τ) (hp : 0 < mass w A)
    (ha : 0 ≤ a) (htest : GeometricTest M (mass w A) a s τ)
    (hf : Growth d s τ f) (hg : Growth d s τ g) :
    (∑ i ∈ Finset.range (M+1), listSum w A i (project d s τ m f)) *
      (∑ i ∈ Finset.range (M+1), listSum w A i (project d s τ m g)) ≤
    (∑ i ∈ Finset.range (M+1), (mass w A)^i) *
      ∑ i ∈ Finset.range (M+1),
        listSum w A i (fun T => project d s τ m f T * project d s τ m g T) := by
  have hf' := hf.projected hd hs hτ m
  have hg' := hg.projected hd hs hτ m
  have h := htest (avg w A (project d s τ m f)) (avg w A (project d s τ m g))
    (hf'.avg_nonneg hw A) (hg'.avg_nonneg hw A)
    (pop.avg_many hf' hw hd (zero_le_one.trans hs) (zero_le_one.trans (hs.trans hτ)) hp ha)
    (pop.avg_many hg' hw hd (zero_le_one.trans hs) (zero_le_one.trans (hs.trans hτ)) hp ha)
  simp only [avg_cancel hp] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => pow_nonneg hp.le _))
  apply Finset.sum_le_sum
  intro n _
  refine le_of_mul_le_mul_left ?_ (pow_pos hp n)
  rw [← mul_assoc, mul_mul_mul_comm, avg_cancel hp, avg_cancel hp]
  exact hA.list hw hd hs hτ n hf hg

lemma Projected.next (hA : Projected d s τ w A m) (pop : Populates d s τ w a A)
    (hw : 0 ≤ w) (hd : 0 < d) (hs : 1 ≤ s) (hτ : s ≤ τ) (hp : 0 < mass w A)
    (ha : 0 ≤ a) (htest : GeometricTest M (mass w A) a s τ) :
    Projected d s τ w (children M A) (m+1) := by
  intro f g hf hg
  rw [sum_children, sum_children, sum_children, mass_children, mul_mul_mul_comm,
    mul_mul_mul_comm w _ w]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hw hw)
  simpa only [listSum, project, tilt_succ, prune_succ] using hA.mix pop hw hd hs hτ hp ha htest hf hg

lemma projected_clip (hlo : 1466/10000 ≤ q) (hhi : q ≤ 1472/10000) (hM : 8 ≤ M) (m : ℕ) :
    Projected (9964/10000) (10214/10000) (10458/10000) (q * (1 - q)) (clip M (m+6)) m := by
  have hw : 125108/1000000 ≤ q * (1 - q) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi), hlo]
  have hw₀ : 0 < q * (1 - q) := by linarith
  have hq₀ : 0 < q := by linarith
  have hq₁ : q < 1 / 2 := by linarith
  induction m with
  | zero => exact projected_zero _ _ _ hw₀.le _
  | succ m ih =>
    have hm := clip_mass hq₀ hq₁ rfl M (m+6)
    have hl := mass_four (M := M) (by omega) hw (clip_mass hq₀ hq₁ rfl M (m+2)).1
    have pop := populates_deep (w := q * (1 - q)) hM (by linarith) m
    rw [show m + 1 + 6 = m + 6 + 1 by omega, clip]
    exact ih.next pop hw₀.le (by norm_num) (by norm_num) (by norm_num) (hw₀.trans_le hm.1) (by norm_num)
      (geometric_lower hM hl (hm.2.trans hhi))

end
end Av1324C30aLB.Triple
