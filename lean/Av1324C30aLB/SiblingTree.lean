module

public import Av1324C30aLB.ForestSums
public import Av1324C30aLB.Covariance

@[expose] public section

namespace Av1324C30aLB.Branched
noncomputable section

variable {w d s a b r : ℝ} {A : Finset PNode} {f g : PlaneForest → ℝ}

lemma Growth.listSum_one (hf : Growth d s f) (hw : 0 ≤ w) (hd : 0 < d)
    (A : Finset PNode) (i : ℕ) :
    mass (w * d) A * listSum w A i f ≤ listSum w A (i + 1) f := by
  rw [listSum_succ, mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw _)
  unfold listSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.one hd t T) (pow_nonneg hw _)

lemma Growth.listSum_two (hf : Growth d s f) (hw : 0 ≤ w) (hd : 0 < d)
    (hs : 0 ≤ s) (A : Finset PNode) (i : ℕ) :
    s * mass (w * d) A ^ 2 * listSum w A i f ≤ listSum w A (i + 2) f := by
  rw [listSum_succ, sq, mass, mul_assoc s, mul_assoc, mul_left_comm s, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [listSum_succ, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw _)
  rw [mul_left_comm s, mul_left_comm (d^t.size), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw _)
  unfold listSum
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf.two hd hs t u T) (pow_nonneg hw T.size))
  ring

def avg (w : ℝ) (A : Finset PNode) (f : PlaneForest → ℝ) (n : ℕ) :=
  listSum w A n f / (mass w A)^n

lemma avg_cancel (hp : 0 < mass w A) (f : PlaneForest → ℝ) (n : ℕ) :
    (mass w A)^n * avg w A f n = listSum w A n f := by
  unfold avg
  exact mul_div_cancel₀ _ (pow_pos hp n).ne'

lemma Growth.avg_nonneg (hf : Growth d s f) (hw : 0 ≤ w) (A : Finset PNode) (i : ℕ) :
    0 ≤ avg w A f i :=
  div_nonneg (listSum_nonneg hw A i hf.nonneg) (pow_nonneg (mass_nonneg hw _) _)

lemma Growth.avg_one (hf : Growth d s f) (hw : 0 ≤ w) (hd : 0 < d)
    (hp : 0 < mass w A) (had : a * mass w A ≤ mass (w * d) A) (i : ℕ) :
    a * avg w A f i ≤ avg w A f (i + 1) := by
  refine le_of_mul_le_mul_left ?_ (pow_pos hp (i + 1))
  rw [avg_cancel hp, pow_succ', mul_mul_mul_comm, avg_cancel hp, mul_comm _ a]
  exact (mul_le_mul_of_nonneg_right had (listSum_nonneg hw A i hf.nonneg)).trans
    (hf.listSum_one hw hd A i)

lemma Growth.avg_two (hf : Growth d s f) (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s)
    (hp : 0 < mass w A) (ha : 0 ≤ a) (had : a * mass w A ≤ mass (w * d) A) (i : ℕ) :
    s * a^2 * avg w A f i ≤ avg w A f (i + 2) := by
  refine le_of_mul_le_mul_left ?_ (pow_pos hp (i + 2))
  rw [avg_cancel hp, pow_add, mul_comm ((mass w A)^i), mul_mul_mul_comm, avg_cancel hp,
    mul_comm _ (s * a ^ 2), mul_assoc s, ← mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha hp.le) had 2) hs)
    (listSum_nonneg hw A i hf.nonneg)).trans (hf.listSum_two hw hd hs A i)

lemma Associated.mix (hA : Associated d s w A) (hw : 0 ≤ w) (hd : 0 < d)
    (hs : 0 ≤ s) (hp : 0 < mass w A)
    {M : ℕ} (hM : 2 ≤ M)
    (ha : 0 < a) (ha1 : a ≤ 1) (had : a * mass w A ≤ mass (w * d) A)
    (hb : 1 ≤ s * a^2) (hab : 1 ≤ a * (s * a^2))
    (hr : 0 ≤ r) (hsl : (1 - a) * (s * a^2) ≤ a * r * (s * a^2 - 1))
    (hbnd : r * (1 + r) * (1 + (mass w A)^2) ≤ mass w A)
    (hf : Growth d s f) (hg : Growth d s g) :
    (∑ i ∈ Finset.range (M+1), listSum w A i f) *
      (∑ i ∈ Finset.range (M+1), listSum w A i g) ≤
    (∑ i ∈ Finset.range (M+1), (mass w A)^i) *
      ∑ i ∈ Finset.range (M+1), listSum w A i (fun T => f T * g T) := by
  have h := sibling_covariance_of_growth hM hp.le ha ha1 hb hab hr hsl hbnd
    (avg w A f) (avg w A g) (hf.avg_nonneg hw A) (hg.avg_nonneg hw A)
    (hf.avg_one hw hd hp had) (hg.avg_one hw hd hp had)
    (hf.avg_two hw hd hs hp ha.le had) (hg.avg_two hw hd hs hp ha.le had)
  simp only [avg_cancel hp] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => pow_nonneg hp.le _))
  apply Finset.sum_le_sum
  intro n _
  refine le_of_mul_le_mul_left ?_ (pow_pos hp n)
  rw [← mul_assoc, mul_mul_mul_comm, avg_cancel hp, avg_cancel hp]
  exact hA.list hw n hf hg

/-- Add one generation with at most M children. -/
def children (M : ℕ) (A : Finset PNode) : Finset PNode :=
  (Finset.range (M + 1)).biUnion fun n => (forests A n).image PNode.node

lemma mem_children (M : ℕ) (A : Finset PNode) (C : PlaneForest) :
    PNode.node C ∈ children M A ↔ C.length ≤ M ∧ ∀ t ∈ C, t ∈ A := by
  simp only [children, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    mem_forests, PNode.node.injEq]
  constructor
  · rintro ⟨n, hn, T, ⟨hT, h⟩, rfl⟩
    exact ⟨by omega, h⟩
  · rintro ⟨hlen, h⟩
    exact ⟨_, Nat.lt_succ_of_le hlen, C, ⟨rfl, h⟩, rfl⟩

lemma sum_children (w : ℝ) (M : ℕ) (A : Finset PNode) (f : PNode → ℝ) :
    (∑ t ∈ children M A, w^t.size * f t) =
    w * ∑ n ∈ Finset.range (M + 1), listSum w A n (fun C => f (.node C)) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ)
      (fun n => (forests A n).image PNode.node) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t ht hg
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨U, hU, hu⟩ := Finset.mem_image.mp hg
    have he : U = T := PNode.node.inj hu
    subst U
    exact hij (((mem_forests A i T).mp hT).1.symm.trans ((mem_forests A j T).mp hU).1)
  rw [children, Finset.sum_biUnion hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_image (show Function.Injective PNode.node from fun _ _ h => PNode.node.inj h).injOn]
  simp only [listSum, PNode.size_node, pow_add, pow_one, Finset.mul_sum, mul_assoc]

lemma mass_children (w : ℝ) (M : ℕ) (A : Finset PNode) :
    mass w (children M A) = w * ∑ n ∈ Finset.range (M + 1), (mass w A)^n := by
  have h := sum_children w M A (fun _ => 1)
  simp only [mul_one, listSum_const] at h
  exact h

lemma Associated.step (hA : Associated d s w A) (hw : 0 ≤ w) (hd : 0 < d)
    (hs : 0 ≤ s) (hp : 0 < mass w A)
    {M : ℕ} (hM : 2 ≤ M)
    (ha : 0 < a) (ha1 : a ≤ 1) (had : a * mass w A ≤ mass (w * d) A)
    (hb : 1 ≤ s * a^2) (hab : 1 ≤ a * (s * a^2))
    (hr : 0 ≤ r) (hsl : (1 - a) * (s * a^2) ≤ a * r * (s * a^2 - 1))
    (hbnd : r * (1 + r) * (1 + (mass w A)^2) ≤ mass w A) :
    Associated d s w (children M A) := by
  intro f g hf hg
  rw [sum_children, sum_children, sum_children, mass_children, mul_mul_mul_comm,
    mul_mul_mul_comm w _ w]
  exact mul_le_mul_of_nonneg_left
    (hA.mix hw hd hs hp hM ha ha1 had hb hab hr hsl hbnd hf hg) (mul_nonneg hw hw)

end
end Av1324C30aLB.Branched
