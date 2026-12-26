module

public import Av1324C30aLB.TripleStep

@[expose] public section

namespace Av1324C30aLB.Triple
noncomputable section

open Av1324C30aLB.Branched (mass mass_nonneg listSum listSum_succ listSum_nonneg listSum_zero
  listSum_const children mass_children sum_children clip mass_leaf clip_mass marker avg avg_cancel
  forests mass_four common_tilt support support_sum support_weight support_mem clip_mem tree_size_bound)

variable {w d s τ a q z θ : ℝ} {m : ℕ}

def cropped (d s τ : ℝ) (m : ℕ) (z θ : ℝ) (A B : PlaneForest) :=
  project d s τ m (fun X => project d s τ m (H_star z θ X) B) A

lemma cropped_swap (d s τ : ℝ) (m : ℕ) (z θ : ℝ) (A B : PlaneForest) :
    cropped d s τ m z θ A B = project d s τ m
      (fun Y => project d s τ m (fun X => H_star z θ X Y) A) B := by
  simp only [cropped, project]
  ring

/-- A terminal tree is kept in the integrating measure together with all
    descendants. In the test function only the lower bound for the contribution
    of these descendants is used. This yields the same geometric law at each
    visible generation up to an arbitrarily small truncation error. -/
lemma approximate {depth minimum : ℕ}
    (hq : 0 < q) (hq' : q < 1 / 2) (hd : 0 < d) (hs : 1 ≤ s) (hτ : s ≤ τ)
    (hA : ∀ M, minimum ≤ M → ∀ m, Projected d s τ (q * (1 - q)) (clip M (m + depth)) m)
    (hR : ∀ A, Growth d s τ (H_star z θ A))
    (hL : ∀ B, Growth d s τ (fun S => H_star z θ S B)) :
    GWApprox z θ q := by
  intro m
  let A := clip (m + minimum) (m + depth)
  have hw₀ := mul_nonneg hq.le (by linarith : 0 ≤ 1 - q)
  have hm := (clip_mass hq hq' rfl (m + minimum) (m + depth)).2
  have hx (B : PlaneForest) :
      Growth d s τ (fun X => project d s τ m (H_star z θ X) B) :=
    (hL (B.map (prune m))).scale (prod_map_nonneg (tilt_nonneg hd hs hτ m) B)
  have hy (T : PlaneForest) :
      Growth d s τ (fun Y => project d s τ m (fun X => H_star z θ X Y) T) :=
    (hR (T.map (prune m))).scale (prod_map_nonneg (tilt_nonneg hd hs hτ m) T)
  refine ⟨support A, cropped d s τ m z θ, ?_, ?_, ?_, ?_,
    support_weight hq rfl hw₀ hm, ?_⟩
  · exact fun T B => ((hx B).projected hd hs hτ m).nonneg T
  · intro T B
    exact ((hx B).project_le hd hs hτ m T).trans ((hR T).project_le hd hs hτ m B)
  · intro T B hT hB
    rw [cropped, project_eq _ hT, project_eq _ hB]
  · intro i S hS
    apply support_mem
    intro t ht
    have ht' := (tree_size_bound S.val ht).trans hS
    exact clip_mem _ _ t (by omega) (by omega)
  · intro i X Y
    have h := (hA (m + minimum) (by omega) m).covariance hd hs hτ hq rfl hw₀ hm i (hy X) (hx Y)
    simp_rw [cropped_swap d s τ m z θ X]
    exact h

lemma growth_of_H {θ : ℝ} (hθ : 0 < θ) (F : PlaneForest → ℝ) (hF : ∀ T, 0 ≤ F T)
    (c : ℝ) (hc : 0 < c)
    (h : ∀ T U, IsLeafAdd T U → d * θ * F T ≤ F U)
    (hs : ∀ T U, IsLeafSiblingAdd T U → s * d * θ * F T ≤ F U)
    (hτ : ∀ T U, IsLeafThirdAdd T U → τ * d * θ * F T ≤ F U) :
    Growth d s τ (fun T => F T / (c * θ^T.size)) := by
  have step (x : ℝ) (T U : PlaneForest) (ht : U.size = T.size + 1)
      (hx : x * θ * F T ≤ F U) :
      x * (F T / (c * θ^T.size)) ≤ F U / (c * θ^U.size) := by
    rw [ht, pow_succ, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx (by positivity))
    ring
  exact ⟨fun T => div_nonneg (hF T) (by positivity), fun T U ht => step _ T U ht.size (h T U ht),
    fun T U ht => step _ T U (IsLeafAdd.of_sibling ht).size (hs T U ht),
    fun T U ht => step _ T U (third_size ht) (hτ T U ht)⟩

lemma chain_of_projection {depth minimum : ℕ}
    (hq : 0 < q) (hq' : q < 1 / 2) (hd : 0 < d) (hs : 1 ≤ s) (hτ : s ≤ τ)
    (hA : ∀ M, minimum ≤ M → ∀ m, Projected d s τ (q * (1 - q)) (clip M (m + depth)) m)
    (hθ : 0 < θ)
    (hR : ∀ A T U, IsLeafAdd T U → d * θ * H z A T ≤ H z A U)
    (hL : ∀ T U B, IsLeafAdd T U → d * θ * H z T B ≤ H z U B)
    (hsR : ∀ A T U, IsLeafSiblingAdd T U → s * d * θ * H z A T ≤ H z A U)
    (hsL : ∀ T U B, IsLeafSiblingAdd T U → s * d * θ * H z T B ≤ H z U B)
    (htR : ∀ A T U, IsLeafThirdAdd T U → τ * d * θ * H z A T ≤ H z A U)
    (htL : ∀ T U B, IsLeafThirdAdd T U → τ * d * θ * H z T B ≤ H z U B) :
    GWChain z θ q := by
  refine GWApprox.chain (approximate hq hq' hd hs hτ hA ?_ ?_) hθ hq hq'
  · intro A
    exact growth_of_H hθ (H z A) (H_nonneg z A) (θ^A.size) (pow_pos hθ _) (hR A) (hsR A) (htR A)
  · intro B
    have h := growth_of_H (d := d) (s := s) (τ := τ) hθ (fun T => H z T B) (fun T => H_nonneg z T B)
      (θ^B.size) (pow_pos hθ _) (fun T U => hL T U B) (fun T U => hsL T U B) (fun T U => htL T U B)
    simpa only [H_star, mul_comm (θ^B.size)] using h

end
end Av1324C30aLB.Triple

namespace Av1324C30aLB

theorem triple_gw_chain {z θ qhat : ℝ} (hθ : 0 < θ)
    (hR : ∀ A T U, IsLeafAdd T U → (9964/10000) * θ * H z A T ≤ H z A U)
    (hL : ∀ T U B, IsLeafAdd T U → (9964/10000) * θ * H z T B ≤ H z U B)
    (hsR : ∀ A T U, IsLeafSiblingAdd T U → (10214/10000) * (9964/10000) * θ * H z A T ≤ H z A U)
    (hsL : ∀ T U B, IsLeafSiblingAdd T U → (10214/10000) * (9964/10000) * θ * H z T B ≤ H z U B)
    (htR : ∀ A T U, IsLeafThirdAdd T U → (10458/10000) * (9964/10000) * θ * H z A T ≤ H z A U)
    (htL : ∀ T U B, IsLeafThirdAdd T U → (10458/10000) * (9964/10000) * θ * H z T B ≤ H z U B)
    (hlo : 1466/10000 ≤ qhat) (hhi : qhat ≤ 1472/10000) :
    GWChain z θ qhat := by
  refine Triple.chain_of_projection (minimum := 8) (depth := 6)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_ hθ hR hL hsR hsL htR htL
  exact fun M hM => Triple.projected_clip hlo hhi hM

end Av1324C30aLB
