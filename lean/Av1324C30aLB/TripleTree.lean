module

public import Av1324C30aLB.MassFour
public import Av1324C30aLB.TriplePrune
public import Av1324C30aLB.ForestSupport
public import Av1324C30aLB.GWApprox

@[expose] public section

namespace Av1324C30aLB.Triple
noncomputable section

open Av1324C30aLB.Branched (mass mass_nonneg listSum listSum_succ listSum_nonneg listSum_zero
  listSum_const children mass_children sum_children clip mass_leaf clip_mass marker avg avg_cancel
  forests mass_four common_tilt support support_sum support_weight support_mem clip_mem tree_size_bound)

variable {w d s τ : ℝ} {A : Finset PNode} {f g : PlaneForest → ℝ} {m : ℕ}

/-- The projected kernels depend on visible trees, and retain the weight of the
    descendants below the cut. At depth zero every tree has the same projection. -/
def Projected (d s τ w : ℝ) (A : Finset PNode) (m : ℕ) : Prop :=
  ∀ f g : PNode → ℝ, Growth d s τ (fun C => f (.node C)) →
    Growth d s τ (fun C => g (.node C)) →
    (∑ t ∈ A, w^t.size * (tilt d s τ m t * f (prune m t))) *
      (∑ t ∈ A, w^t.size * (tilt d s τ m t * g (prune m t))) ≤
    mass w A * ∑ t ∈ A, w^t.size *
      (tilt d s τ m t * f (prune m t) * (tilt d s τ m t * g (prune m t)))

lemma projected_zero (d s τ : ℝ) (hw : 0 ≤ w) (A : Finset PNode) :
    Projected d s τ w A 0 := by
  intro f g hf hg
  have he : ∀ t, prune 0 t = .node [] := fun _ => rfl
  simp_rw [he]
  exact common_tilt A w hw (tilt d s τ 0) _ _ (hf.nonneg []) (hg.nonneg [])

lemma project_cons (d s τ : ℝ) (m : ℕ) (f : PlaneForest → ℝ) (t : PNode) (T : PlaneForest) :
    project d s τ m f (t :: T) =
      tilt d s τ m t * project d s τ m (fun U => f (prune m t :: U)) T := by
  simp only [project, List.map_cons, List.prod_cons, mul_assoc]

lemma project_sum_cons (w : ℝ) (A : Finset PNode) (n : ℕ) (d s τ : ℝ)
    (m : ℕ) (f : PlaneForest → ℝ) (t : PNode) :
    listSum w A n (fun T => project d s τ m f (t :: T)) =
    tilt d s τ m t * listSum w A n (project d s τ m (fun U => f (prune m t :: U))) := by
  unfold listSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  dsimp only
  rw [project_cons, mul_left_comm]

lemma Growth.project_mean (hf : Growth d s τ f) (hd : 0 < d) (hs : 1 ≤ s) (hτ : s ≤ τ)
    (hw : 0 ≤ w) (A : Finset PNode) (n m : ℕ) :
    Growth d s τ (fun C => listSum w A n (project d s τ m (fun T => f (.node C :: T)))) where
  nonneg C := listSum_nonneg hw A n ((hf.cons (.node C)).projected hd hs hτ m).nonneg
  leaf C E h := by
    simp only [listSum, project, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    rw [mul_left_comm, mul_left_comm d]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hf.leaf _ _ (IsLeafAdd.inside [] (T.map (prune m)) C E h))
      (prod_map_nonneg (tilt_nonneg hd hs hτ m) T)) (pow_nonneg hw _)
  sibling C E h := by
    simp only [listSum, project, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    rw [mul_left_comm, mul_left_comm (s * d)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hf.sibling _ _ (IsLeafSiblingAdd.inside [] (T.map (prune m)) C E h))
      (prod_map_nonneg (tilt_nonneg hd hs hτ m) T)) (pow_nonneg hw _)

  third C E h := by
    simp only [listSum, project, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    rw [mul_left_comm, mul_left_comm (τ * d)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hf.third _ _ (IsLeafThirdAdd.inside [] (T.map (prune m)) C E h))
      (prod_map_nonneg (tilt_nonneg hd hs hτ m) T)) (pow_nonneg hw _)

lemma Projected.list (ha : Projected d s τ w A m) (hw : 0 ≤ w)
    (hd : 0 < d) (hs : 1 ≤ s) (hτ : s ≤ τ) (n : ℕ) (hf : Growth d s τ f) (hg : Growth d s τ g) :
    listSum w A n (project d s τ m f) * listSum w A n (project d s τ m g) ≤
      mass w A^n * listSum w A n (fun T => project d s τ m f T * project d s τ m g T) := by
  induction n generalizing f g with
  | zero => simp [listSum_zero]
  | succ n ih =>
    rw [listSum_succ, listSum_succ, listSum_succ, pow_succ', mul_assoc]
    simp_rw [project_sum_cons]
    refine (ha (fun t => listSum w A n (project d s τ m (fun T => f (t :: T))))
      (fun t => listSum w A n (project d s τ m (fun T => g (t :: T))))
      (hf.project_mean hd hs hτ hw A n m) (hg.project_mean hd hs hτ hw A n m)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hw A)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [mul_left_comm ((mass w A)^n)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw _)
    rw [mul_mul_mul_comm]
    have h := ih (hf.cons (prune m t)) (hg.cons (prune m t))
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg (tilt d s τ m t) |>.trans_eq (sq _))).trans ?_
    rw [mul_left_comm _ ((mass w A)^n)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mass_nonneg hw _) _)
    unfold listSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    dsimp only
    rw [project_cons, project_cons]
    exact le_of_eq (by ring)

lemma Projected.covariance (ha : Projected d s τ w A m) (hd : 0 < d) (hs : 1 ≤ s) (hτ : s ≤ τ)
    {q : ℝ} (hq : 0 < q) (hw : w = q * (1 - q)) (hw₀ : 0 ≤ w)
    (hm : mass w A ≤ q) (n : ℕ) (hf : Growth d s τ f) (hg : Growth d s τ g) :
    (∑ S ∈ support A n, nuWeight q n S.val * project d s τ m f S.val) *
      (∑ S ∈ support A n, nuWeight q n S.val * project d s τ m g S.val) ≤
    ∑ S ∈ support A n,
      nuWeight q n S.val * (project d s τ m f S.val * project d s τ m g S.val) := by
  rw [support_sum q A n (project d s τ m f), support_sum q A n (project d s τ m g),
    support_sum q A n (fun T => project d s τ m f T * project d s τ m g T),
    ← hw, div_mul_div_comm, div_le_div_iff₀ (mul_pos (pow_pos hq n) (pow_pos hq n)) (pow_pos hq n)]
  have h := (ha.list hw₀ hd hs hτ n hf hg).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg hw₀ _) hm n)
      (listSum_nonneg hw₀ A n (fun T => mul_nonneg
        ((hf.projected hd hs hτ m).nonneg T) ((hg.projected hd hs hτ m).nonneg T))))
  refine (mul_le_mul_of_nonneg_right h (pow_pos hq _).le).trans (le_of_eq ?_)
  ring

end
end Av1324C30aLB.Triple
