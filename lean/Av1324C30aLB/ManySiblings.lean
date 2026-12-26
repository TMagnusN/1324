module

public import Av1324C30aLB.ClippedForest

@[expose] public section

namespace Av1324C30aLB.Branched
noncomputable section

variable {w d s a : ℝ} {A : Finset PNode} {f : PlaneForest → ℝ}

def marker (f : PlaneForest → ℝ) (T : PlaneForest) := f (.node [] :: T)

/-- Reserve a leaf at the front to receive arbitrary descendant trees later. -/
lemma Growth.first (hf : Growth d s f) (hd : 0 < d) (t : PNode) (T : PlaneForest) :
    d^t.size * marker f T ≤ d * f (t :: T) := by
  obtain ⟨C⟩ := t
  rw [PNode.size_node, pow_add, pow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.populate hd [] C T) hd.le

/-- Keep the reserved leaf and insert its next sibling. -/
lemma Growth.after (hf : Growth d s f) (hd : 0 < d) (t : PNode) (T : PlaneForest) :
    s * d^t.size * marker f T ≤ marker f (t :: T) := by
  obtain ⟨C⟩ := t
  have h : s * d * marker f T ≤ f (.node [] :: .node [] :: T) :=
    hf.sibling _ _ (IsLeafSiblingAdd.sib [] T)
  rw [PNode.size_node, pow_add, pow_one]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h
    (pow_pos hd (PlaneForest.size C)).le).trans (hf.populate hd [PNode.node []] C T))
  ring

lemma listSum_cons_le {g : PlaneForest → ℝ} {u v : ℝ} (hw : 0 ≤ w)
    (A : Finset PNode) (i : ℕ)
    (h : ∀ t : PNode, ∀ T, u * d^t.size * f T ≤ v * g (t :: T)) :
    u * mass (w * d) A * listSum w A i f ≤ v * listSum w A (i + 1) g := by
  rw [mass, Finset.mul_sum, Finset.sum_mul, listSum_succ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  unfold listSum
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (h t T)
    (mul_nonneg (pow_nonneg hw t.size) (pow_nonneg hw T.size))).trans (le_of_eq ?_)) <;> ring

lemma Growth.listSum_many (hf : Growth d s f) (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s)
    (A : Finset PNode) (k i : ℕ) :
    s^k * (mass (w * d) A)^(k+1) * listSum w A i f ≤ listSum w A (i + (k + 1)) f := by
  have hm := mass_nonneg (mul_nonneg hw hd.le) A
  have hm₀ : d * listSum w A i f ≤ listSum w A i (marker f) := by
    unfold listSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.leaf _ _ (IsLeafAdd.root [] T)) (pow_nonneg hw _)
  have hg (j : ℕ) : (s * mass (w * d) A)^j * (d * listSum w A i f) ≤
      listSum w A (i + j) (marker f) := by
    induction j with
    | zero => simpa using hm₀
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left ih (mul_nonneg hs hm)).trans ?_
      simpa only [one_mul, Nat.add_assoc] using
        listSum_cons_le (u := s) (v := 1) (d := d) (f := marker f) (g := marker f) hw A (i+j)
          (fun t T => by simpa only [one_mul] using hf.after hd t T)
  have ht := listSum_cons_le (u := 1) (v := d) (d := d) (f := marker f) (g := f) hw A (i+k)
    (fun t T => by simpa only [one_mul] using hf.first hd t T)
  rw [one_mul] at ht
  refine le_of_mul_le_mul_left ?_ hd
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hg k) hm).trans ht)
  rw [mul_pow, pow_succ]
  ring

lemma Growth.avg_many (hf : Growth d s f) (hw : 0 ≤ w) (hd : 0 < d) (hs : 0 ≤ s)
    (hp : 0 < mass w A) (ha : 0 ≤ a) (had : a * mass w A ≤ mass (w * d) A) (k i : ℕ) :
    s^k * a^(k+1) * avg w A f i ≤ avg w A f (i + (k + 1)) := by
  refine le_of_mul_le_mul_left ?_ (pow_pos hp (i + (k + 1)))
  rw [avg_cancel hp, pow_add (mass w A) i, mul_comm ((mass w A)^i), mul_mul_mul_comm,
    avg_cancel hp, mul_comm _ (s^k * a^(k+1)), mul_assoc (s^k), ← mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha hp.le) had _) (pow_nonneg hs k))
    (listSum_nonneg hw A i hf.nonneg)).trans (hf.listSum_many hw hd hs A k i)

end
end Av1324C30aLB.Branched
