module

public import Av1324C30aLB.ClippedForest

@[expose] public section

namespace Av1324C30aLB.Branched
noncomputable section

variable {w q d s : ℝ} {A : Finset PNode} {f g : PlaneForest → ℝ}

/-- Restriction of forests with a given number of roots to the finite set A. -/
def support (A : Finset PNode) (n : ℕ) : Finset {S : PlaneForest // S.length = n} :=
  (forests A n).attach.map
    ⟨fun S : ↥(forests A n) => ⟨S.val, ((mem_forests A n S.val).mp S.property).1⟩,
      by
        intro X Y h
        apply Subtype.ext
        exact congrArg (fun x : { S : PlaneForest // S.length = n } => x.val) h⟩

lemma support_mem {n : ℕ} {S : {S : PlaneForest // S.length = n}} (h : ∀ t ∈ S.val, t ∈ A) :
    S ∈ support A n := by
  rw [support]
  refine Finset.mem_map.mpr ⟨⟨S.val, (mem_forests A n S.val).mpr ⟨S.property, h⟩⟩, ?_, rfl⟩
  exact Finset.mem_attach _ _

lemma support_sum (q : ℝ) (A : Finset PNode) (n : ℕ) (f : PlaneForest → ℝ) :
    (∑ S ∈ support A n, nuWeight q n S.val * f S.val) =
    listSum (q * (1 - q)) A n f / q^n := by
  rw [support, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, nuWeight, div_eq_mul_inv, mul_right_comm _ (q^n)⁻¹, ← Finset.sum_mul]
  rw [Finset.sum_attach (forests A n) (fun T => (q * (1 - q))^T.size * f T)]
  rfl

lemma support_weight (hq : 0 < q) (hw : w = q * (1 - q))
    (hw₀ : 0 ≤ w) (hm : mass w A ≤ q) (n : ℕ) : (∑ S ∈ support A n, nuWeight q n S.val) ≤ 1 := by
  have h := support_sum q A n (fun _ => 1)
  simp only [mul_one, listSum_const, ← hw] at h
  rw [h, div_le_iff₀ (pow_pos hq n), one_mul]
  exact pow_le_pow_left₀ (mass_nonneg hw₀ _) hm _

lemma Associated.support_covariance (ha : Associated d s w A)
    (hq : 0 < q) (hw : w = q * (1 - q)) (hw₀ : 0 ≤ w)
    (hm : mass w A ≤ q) (n : ℕ) (hf : Growth d s f) (hg : Growth d s g) :
    (∑ S ∈ support A n, nuWeight q n S.val * f S.val) *
      (∑ S ∈ support A n, nuWeight q n S.val * g S.val) ≤
    ∑ S ∈ support A n, nuWeight q n S.val * (f S.val * g S.val) := by
  rw [support_sum q A n f, support_sum q A n g, support_sum q A n (fun T => f T * g T),
    ← hw, div_mul_div_comm, div_le_div_iff₀ (mul_pos (pow_pos hq n) (pow_pos hq n)) (pow_pos hq n)]
  have h := (ha.list hw₀ n hf hg).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg hw₀ _) hm n)
      (listSum_nonneg hw₀ A n (fun T => mul_nonneg (hf.nonneg T) (hg.nonneg T))))
  refine (mul_le_mul_of_nonneg_right h (pow_pos hq _).le).trans (le_of_eq ?_)
  ring

lemma finite_of_clip {z θ : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    {K : ℕ} (hA : ∀ M n, K ≤ M → Associated d s (q * (1 - q)) (clip M n))
    (hR : ∀ A, Growth d s (H_star z θ A))
    (hL : ∀ B, Growth d s (fun S => H_star z θ S B)) :
    GWFinite z θ q := by
  intro M
  let A := clip (M + K) M
  have hw₀ := mul_nonneg hq.le (by linarith : 0 ≤ 1 - q)
  have hm := (clip_mass hq hq' rfl (M + K) M).2
  refine ⟨support A, ?_, support_weight hq rfl hw₀ hm, ?_⟩
  · intro i S hS
    apply support_mem
    intro t ht
    exact clip_mem _ _ t ((tree_size_bound S.val ht).trans (by omega)) ((tree_size_bound S.val ht).trans hS)
  · intro i X Y
    exact (hA (M + K) M (by omega)).support_covariance hq rfl hw₀ hm i (hR X) (hL Y)

lemma growth_of_H {θ : ℝ} (hθ : 0 < θ) (F : PlaneForest → ℝ) (hF : ∀ T, 0 ≤ F T)
    (c : ℝ) (hc : 0 < c)
    (h : ∀ T U, IsLeafAdd T U → d * θ * F T ≤ F U)
    (hs : ∀ T U, IsLeafSiblingAdd T U → s * d * θ * F T ≤ F U) :
    Growth d s (fun T => F T / (c * θ^T.size)) := by
  have step (x : ℝ) (T U : PlaneForest) (ht : IsLeafAdd T U)
      (hx : x * θ * F T ≤ F U) :
      x * (F T / (c * θ^T.size)) ≤ F U / (c * θ^U.size) := by
    rw [ht.size, pow_succ, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx (by positivity))
    ring
  exact ⟨fun T => div_nonneg (hF T) (by positivity), fun T U ht => step _ T U ht (h T U ht),
    fun T U ht => step _ T U (IsLeafAdd.of_sibling ht) (hs T U ht)⟩

lemma finite_of_H {z θ : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    {K : ℕ} (hA : ∀ M n, K ≤ M → Associated d s (q * (1 - q)) (clip M n))
    (hθ : 0 < θ)
    (hR : ∀ A T U, IsLeafAdd T U → d * θ * H z A T ≤ H z A U)
    (hL : ∀ T U B, IsLeafAdd T U → d * θ * H z T B ≤ H z U B)
    (hsR : ∀ A T U, IsLeafSiblingAdd T U → s * d * θ * H z A T ≤ H z A U)
    (hsL : ∀ T U B, IsLeafSiblingAdd T U → s * d * θ * H z T B ≤ H z U B) :
    GWFinite z θ q := by
  refine finite_of_clip hq hq' hA ?_ ?_
  · intro A
    exact growth_of_H hθ (H z A) (H_nonneg z A) (θ^A.size) (pow_pos hθ _) (hR A) (hsR A)
  · intro B
    have h := growth_of_H (d := d) (s := s) hθ (fun T => H z T B) (fun T => H_nonneg z T B)
      (θ^B.size) (pow_pos hθ _) (fun T U => hL T U B) (fun T U => hsL T U B)
    simpa only [H_star, mul_comm (θ^B.size)] using h

end
end Av1324C30aLB.Branched
