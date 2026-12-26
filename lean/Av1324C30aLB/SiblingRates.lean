module

public import Av1324C30aLB.FlowDual

/-!
# Uniform sibling gain

The dual prices are checked at a single lower endpoint of the activity.
For larger activities, both transfer inequalities and the forest-weight
bound remain valid.
-/

@[expose] public section

namespace Av1324C30aLB

open SiblingFlow SiblingFull
local notation "R" => ENNReal.ofReal

/-- A weighted insertion estimate at either end of a connector. -/
def InsertionBound (L : PlaneForest → PlaneForest → Prop) (F D t θ : ℝ) : Prop :=
  ∀ {z μ δ : ℝ} {G : PlaneForest → ENNReal} {S T : PlaneForest}, L S T →
    0 < z → 0 < μ → 0 ≤ δ → 0 ≤ t → 0 < 1 - z * μ * δ → t ≤ z * μ / (1 - z * μ * δ) →
    (∀ U V, IsLeafAdd U V → R μ * G U ≤ G V) →
    (∀ U V, IsLeafSiblingAdd U V → (1 + R δ) * R μ * G U ≤ G V) →
    T_op (R z) G S ≠ ⊤ → 1 ≤ F → 0 ≤ D →
    R F ≤ bfsForestSum (R z * R μ) (1 + R δ) →
    R D ≤ bonus (R z * R μ) (1 + R δ) (R δ) →
    0 ≤ θ → θ ≤ F ^ 2 → R θ * T_op (R z) G S ≤ T_op (R z) G T

/-- A certificate usable for every activity in the interval [x, 1/8). -/
theorem prop_of_insertion {z x μ δ u F D t θ : ℝ} {L : PlaneForest → PlaneForest → Prop}
    (mirror : ∀ {S T}, L S T → L S.mirror T.mirror)
    (hx : 0 < x) (hxz : x ≤ z) (hz8 : 8 * z < 1)
    (hm : 1 < μ) (hm0 : μ * (μ - 1) / ((2 * μ - 1) ^ 2) ≤ x)
    (hd : 0 ≤ δ) (hm1 : (1 + δ) * μ ≤ (1 - 3 * x) / (1 - 4 * x))
    (hδ : μ * δ < 8)
    (hu : 0 < u) (hgu : (1 + δ) * u < 1)
    (hmid : 2 * (1 + δ) * u < 1 + δ * (x * μ))
    (hquad : (1 + δ) * u * u - (1 + δ * (x * μ)) * u + x * μ > 0)
    (hf : 1 ≤ F) (hflow : F ≤ 1 + u / (1 - (1 + δ) * u))
    (hd0 : 0 ≤ D) (hdlow : D ≤ δ * (F - 1) * F)
    (ht : 0 ≤ t) (htop : t * (1 - x * μ * δ) ≤ x * μ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ F ^ 2)
    (payoff : InsertionBound L F D t θ) :
    (∀ S₁ S Sp, L S Sp → θ * H z S₁ S ≤ H z S₁ Sp) ∧
    (∀ S Sp S₂, L S Sp → θ * H z S S₂ ≤ H z Sp S₂) := by
  have hz := hx.trans_le hxz
  have hμ := zero_lt_one.trans hm
  have h1 : (1 + δ) * μ ≤ (1 - 3 * z) / (1 - 4 * z) := by
    refine hm1.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hden : 0 < 1 - z * μ * δ := by
    rw [mul_assoc]
    linarith [mul_lt_mul_of_pos_left hδ hz]
  have hxm := mul_le_mul_of_nonneg_right hxz hμ.le
  have hτ : t ≤ z * μ / (1 - z * μ * δ) := by
    rw [le_div_iff₀ hden]
    refine le_trans ?_ (htop.trans hxm)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hxm hd) 1) ht
  have hF : R F ≤ bfsForestSum (R z * R μ) (1 + R δ) := by
    rw [← ENNReal.ofReal_mul hz.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) hd]
    refine (ENNReal.ofReal_le_ofReal hflow).trans (bfsForestSum_ge_of_cert
      (mul_pos hz hμ) (by linarith) hu hgu ?_ ?_)
    · rw [add_sub_cancel_left]
      exact hmid.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hxm hd) 1)
    · rw [add_sub_cancel_left]
      have d : 0 ≤ 1 - δ * u := by linarith
      linarith only [hquad, mul_le_mul_of_nonneg_right hxm d]
  have hD : R D ≤ bonus (R z * R μ) (1 + R δ) (R δ) := by
    have hm1F : R (F - 1) ≤
        bfsTreeSum (R z * R μ) (1 + R δ) * bfsTailSum (R z * R μ) (1 + R δ) := by
      apply ENNReal.le_of_add_le_add_left (a := 1) ENNReal.one_ne_top
      rw [← bfsForestSum_eq]
      convert hF using 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
      ring_nf
    refine (ENNReal.ofReal_le_ofReal hdlow).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hd (sub_nonneg.mpr hf)), ENNReal.ofReal_mul hd]
    exact mul_le_mul' (mul_le_mul' (le_refl _) hm1F) hF
  have right : ∀ S₁ S Sp, L S Sp → θ * H z S₁ S ≤ H z S₁ Sp := by
    intro S₁ S Sp hs
    let g := fun U : PlaneForest => (f S₁ U : ENNReal)
    let G := T_op (R z) g
    have mono : ∀ U V, IsLeafAdd U V → g U ≤ g V :=
      fun _ _ h => Nat.cast_le.mpr (f_mono_right h)
    have h0 : ∀ U V, IsLeafAdd U V → R μ * G U ≤ G V :=
      fun _ _ h => transfer_psi0 hz (by linarith) hm (hm0.trans hxz) mono h
    have hsib : ∀ U V, IsLeafSiblingAdd U V → (1 + R δ) * R μ * G U ≤ G V := by
      intro U V h
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hd,
          ← ENNReal.ofReal_mul (by positivity)]
      exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1) zero_le).trans
        (transfer_psi1 hz (by linarith) mono h)
    have hh : R θ * H_enn (R z) S₁ S ≤ H_enn (R z) S₁ Sp :=
      payoff hs hz hμ hd ht hden hτ h0 hsib (H_enn_ne_top hz hz8 _ _)
        hf hd0 hF hD hθ0 hθ
    have h := ENNReal.toReal_mono (H_enn_ne_top hz hz8 S₁ Sp) hh
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0] at h
  refine ⟨right, fun S Sp S₂ h => ?_⟩
  rw [H_mirror_symm z S S₂, H_mirror_symm z Sp S₂]
  exact right _ _ _ (mirror h)

theorem prop_sibling_dual {z x μ δ u F D t θ : ℝ} {w : Prices} {n : ℕ}
    (hx : 0 < x) (hxz : x ≤ z) (hz8 : 8 * z < 1)
    (hm : 1 < μ) (hm0 : μ * (μ - 1) / ((2 * μ - 1) ^ 2) ≤ x)
    (hd : 0 ≤ δ) (hm1 : (1 + δ) * μ ≤ (1 - 3 * x) / (1 - 4 * x))
    (hδ : μ * δ < 8)
    (hu : 0 < u) (hgu : (1 + δ) * u < 1)
    (hmid : 2 * (1 + δ) * u < 1 + δ * (x * μ))
    (hquad : (1 + δ) * u * u - (1 + δ * (x * μ)) * u + x * μ > 0)
    (hf : 1 ≤ F) (hflow : F ≤ 1 + u / (1 - (1 + δ) * u))
    (hd0 : 0 ≤ D) (hdlow : D ≤ δ * (F - 1) * F)
    (ht : 0 ≤ t) (htop : t * (1 - x * μ * δ) ≤ x * μ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ F ^ 2)
    (hw : ∀ b k, 0 ≤ w b k) (hc : Covers w n F D t θ) :
    (∀ S₁ S Sp, IsLeafSiblingAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp) ∧
    (∀ S Sp S₂, IsLeafSiblingAdd S Sp → θ * H z S S₂ ≤ H z Sp S₂) := by
  refine prop_of_insertion (L := IsLeafSiblingAdd) IsLeafSiblingAdd.mirror hx hxz hz8
    hm hm0 hd hm1 hδ hu hgu hmid hquad hf hflow hd0 hdlow ht htop hθ0 hθ ?_
  intro z μ δ G S T h hz hμ hδ' ht' hden htop' h0 h1 hne hf' hd' hF hD hθ0' hθ'
  obtain ⟨k, hk⟩ := exists_postLeafSibEmbed h
  exact SiblingFlow.bound hk hz hμ hδ' ht' hden htop' h0 h1 hne hf' hd' hF hD hθ0' hθ' hw hc

namespace SiblingFlow

private noncomputable def prices (a : Bool) (k : ℕ) : ℝ :=
  (((if a then [26955048, 64551946, 115703183, 182351466, 258227060, 287445139]
    else [17322853, 42740622, 74697208, 114164035, 159782625, 189000704]).getD k 0 : ℕ) : ℝ) / 100000000

private lemma cover_prices :
    Covers prices 6 (113582831 / 100000000) (233471 / 100000000) (1315773 / 12500000) (29560901 / 25000000) := by
  intro a j
  cases a <;> fin_cases j <;>
    norm_num [prices, pay, source, target, part, gain, Finset.sum_range_succ, List.getD]

end SiblingFlow

/-- The adjacent leaf bound for growth constants at most 10.76. -/
theorem prop_sibling_full {z θsib : ℝ}
    (hz : 25 / 269 ≤ z) (hz8 : 8 * z < 1)
    (hθ : θsib ≤ 29560901 / 25000000) :
    (∀ S₁ S Sp, IsLeafSiblingAdd S Sp → θsib * H z S₁ S ≤ H z S₁ Sp) ∧
    (∀ S Sp S₂, IsLeafSiblingAdd S Sp → θsib * H z S S₂ ≤ H z Sp S₂) := by
  have hw : ∀ a k, 0 ≤ prices a k := by
    intro a k
    unfold prices
    positivity
  have h := prop_sibling_dual (μ := 113081613 / 100000000) (δ := 1513319 / 100000000) (u := 11936923 / 100000000)
    (by norm_num) hz hz8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw cover_prices
  constructor
  · intro S₁ S Sp hs
    exact (mul_le_mul_of_nonneg_right hθ (H_nonneg z S₁ S)).trans (h.1 S₁ S Sp hs)
  · intro S Sp S₂ hs
    exact (mul_le_mul_of_nonneg_right hθ (H_nonneg z S S₂)).trans (h.2 S Sp S₂ hs)

end Av1324C30aLB
