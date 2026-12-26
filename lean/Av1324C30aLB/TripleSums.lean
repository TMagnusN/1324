module

public import Av1324C30aLB.ManySiblings
public import Av1324C30aLB.Swap

@[expose] public section

namespace Av1324C30aLB.Triple
noncomputable section
open Av1324C30aLB.Branched (mass listSum avg listSum_nonneg mass_nonneg)

/-- Separate the first, second and all subsequent children. -/
structure Growth (d s τ : ℝ) (f : PlaneForest → ℝ) : Prop where
  nonneg : ∀ T, 0 ≤ f T
  leaf : ∀ F G, IsLeafAdd F G → d * f F ≤ f G
  sibling : ∀ F G, IsLeafSiblingAdd F G → s * d * f F ≤ f G
  third : ∀ F G, IsLeafThirdAdd F G → τ * d * f F ≤ f G

variable {d s τ w : ℝ} {f g : PlaneForest → ℝ}

lemma Growth.basic (hf : Growth d s τ f) : Branched.Growth d s f :=
  ⟨hf.nonneg, hf.leaf, hf.sibling⟩

lemma Growth.grow (hf : Growth d s τ f) (hd : 0 < d) {F G : PlaneForest}
    (h : IsLeafAddStar F G) : d^G.size * f F ≤ d^F.size * f G :=
  hf.basic.grow hd h

lemma Growth.populate (hf : Growth d s τ f) (hd : 0 < d) (L C R : PlaneForest) :
    d^C.size * f (L ++ [PNode.node []] ++ R) ≤ f (L ++ [PNode.node C] ++ R) :=
  hf.basic.populate hd L C R

lemma Growth.cons (hf : Growth d s τ f) (t : PNode) :
    Growth d s τ (fun T => f (t :: T)) where
  nonneg _ := hf.nonneg _
  leaf _ _ h := hf.leaf _ _ (h.append_left [t])
  sibling _ _ h := hf.sibling _ _ (h.append_left [t])
  third _ _ h := hf.third _ _ (h.append_left [t])

lemma Growth.mean (hf : Growth d s τ f) (hw : 0 ≤ w) (A : Finset PNode) (n : ℕ) :
    Growth d s τ (fun C => listSum w A n fun T => f (.node C :: T)) where
  nonneg := (hf.basic.mean hw A n).nonneg
  leaf := (hf.basic.mean hw A n).leaf
  sibling := (hf.basic.mean hw A n).sibling
  third C E h := by
    simp only [listSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hf.third _ _ (IsLeafThirdAdd.inside [] T C E h)) (by positivity)

lemma Growth.avg_nonneg (hf : Growth d s τ f) (hw : 0 ≤ w) (A : Finset PNode) (i : ℕ) :
    0 ≤ avg w A f i := hf.basic.avg_nonneg hw A i

lemma third_size {F G : PlaneForest} (h : IsLeafThirdAdd F G) :
    G.size = F.size + 1 := by
  induction h with
  | sib A B => simp [PlaneForest.size_append]; omega
  | inside A B C E _ ih => simp [PlaneForest.size_append, ih]; omega

end
end Av1324C30aLB.Triple
