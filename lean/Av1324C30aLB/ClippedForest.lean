module

public import Av1324C30aLB.SiblingTree
public import Av1324C30aLB.GWFinite

@[expose] public section

namespace Av1324C30aLB.Branched
noncomputable section

/-- Restrict both the number of children and the depth. We keep the original
    weights of the surviving trees. -/
def clip (M : ℕ) : ℕ → Finset PNode
  | 0 => {PNode.node []}
  | n + 1 => children M (clip M n)

lemma mass_leaf (M : ℕ) (w : ℝ) : mass w (clip M 0) = w := by
  simp [mass, clip]

lemma forest_length_bound (F : PlaneForest) : F.length ≤ F.size := by
  induction F with
  | nil => simp
  | cons t T ih =>
    obtain ⟨C⟩ := t
    simp only [List.length_cons, PlaneForest.size_cons, PNode.size_node]
    omega

lemma tree_size_bound (F : PlaneForest) {t : PNode} (ht : t ∈ F) : t.size ≤ F.size := by
  induction F with
  | nil => simp at ht
  | cons u U ih =>
    rw [PlaneForest.size_cons]
    rcases List.mem_cons.mp ht with h | h
    · rw [h]; omega
    · have := ih h
      omega

lemma clip_mem (M n : ℕ) (t : PNode) (hm : t.size ≤ M) (hn : t.size ≤ n) :
    t ∈ clip M n := by
  induction n generalizing t with
  | zero => obtain ⟨C⟩ := t; simp at hn
  | succ n ih =>
    obtain ⟨C⟩ := t
    rw [clip, mem_children]
    rw [PNode.size_node] at hm hn
    refine ⟨(forest_length_bound C).trans (by omega), ?_⟩
    intro u hu
    have := tree_size_bound C hu
    exact ih u (by omega) (by omega)

lemma partial_geom (x : ℝ) (n : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range n, x^k) = 1 - x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

variable {w q d a : ℝ}

lemma clip_mass (hq₀ : 0 < q) (hq₁ : q < 1 / 2)
    (hw : w = q * (1 - q)) (M n : ℕ) :
    w ≤ mass w (clip M n) ∧ mass w (clip M n) ≤ q := by
  have hw₀ : 0 < w := by rw [hw]; exact mul_pos hq₀ (by linarith)
  induction n with
  | zero =>
    rw [mass_leaf, hw]
    exact ⟨le_rfl, by nlinarith⟩
  | succ n ih =>
    rw [clip, mass_children]
    have hnn := hw₀.le.trans ih.1
    constructor
    · refine le_mul_of_one_le_right hw₀.le ?_
      have h := Finset.single_le_sum
        (f := fun i => mass w (clip M n)^i)
        (fun i _ => pow_nonneg hnn i)
        (show 0 ∈ Finset.range (M + 1) by simp)
      simpa using h
    · calc
        _ ≤ w * ∑ i ∈ Finset.range (M+1), q^i := by
          apply mul_le_mul_of_nonneg_left _ hw₀.le
          exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hnn ih.2 i
        _ ≤ q := by
          rw [hw, mul_assoc, partial_geom]
          exact mul_le_of_le_one_right hq₀.le (sub_le_self _ (pow_nonneg hq₀.le _))

lemma clip_mass_lower {M : ℕ} (hM : 2 ≤ M) (n : ℕ) (hw : 0 ≤ w)
    (hlo : w ≤ mass w (clip M n)) :
    w * (1 + w + w^2) ≤ mass w (clip M (n + 1)) := by
  rw [clip, mass_children]
  apply mul_le_mul_of_nonneg_left _ hw
  calc
    _ = ∑ i ∈ Finset.range 3, w^i := by norm_num [Finset.sum_range_succ]
    _ ≤ ∑ i ∈ Finset.range 3, mass w (clip M n)^i :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hw hlo _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ => pow_nonneg (hw.trans hlo) i)

/-- Uniform bound for the loss from the new descendants. -/
lemma clip_tilt (hq₀ : 0 < q) (hq₁ : q < 1 / 2)
    (hw : w = q * (1 - q)) (ha : 0 < a) (had : a ≤ d) (hd : d ≤ 1)
    (hr : a * (1 - a * q) ≤ d * (1 - q))
    (M n : ℕ) : a * mass w (clip M n) ≤ mass (w * d) (clip M n) := by
  have hw₀ : 0 < w := by rw [hw]; exact mul_pos hq₀ (by linarith)
  have hd₀ := ha.trans_le had
  induction n with
  | zero =>
    rw [mass_leaf, mass_leaf, mul_comm a]
    exact mul_le_mul_of_nonneg_left had hw₀.le
  | succ n ih =>
    rw [clip, mass_children, mass_children, mul_assoc w d, mul_left_comm a]
    apply mul_le_mul_of_nonneg_left _ hw₀.le
    let p := mass w (clip M n)
    have hpq : p ≤ q := (clip_mass hq₀ hq₁ hw M n).2
    have hp₀ : 0 < p := hw₀.trans_le (clip_mass hq₀ hq₁ hw M n).1
    have hp₁ : p < 1 := by linarith
    have hap : a * p ≤ p := mul_le_of_le_one_left hp₀.le (had.trans hd)
    have he : a * (1 - a * p) ≤ d * (1 - p) := by
      have had' : a^2 ≤ d := by nlinarith
      nlinarith only [hr, mul_nonneg (sub_nonneg.mpr had') (sub_nonneg.mpr hpq)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.range (M + 1)) fun i _ =>
        pow_le_pow_left₀ (mul_pos ha hp₀).le ih i) hd₀.le)
    refine le_of_mul_le_mul_left ?_ (mul_pos (sub_pos.mpr hp₁)
      (sub_pos.mpr (hap.trans_lt hp₁)))
    change _ * (a * ∑ i ∈ Finset.range (M+1), p^i) ≤
      _ * (d * ∑ i ∈ Finset.range (M+1), (a * p)^i)
    rw [show ∀ L : ℝ, (1 - p) * (1 - a * p) * (a * L) =
        a * (1 - a * p) * ((1 - p) * L) from fun _ => by ring,
      show ∀ L : ℝ, (1 - p) * (1 - a * p) * (d * L) =
        d * (1 - p) * ((1 - a * p) * L) from fun _ => by ring,
      partial_geom, partial_geom]
    exact mul_le_mul he (sub_le_sub_left (pow_le_pow_left₀ (mul_pos ha hp₀).le hap _) _)
      (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)) (mul_pos hd₀ (sub_pos.mpr hp₁)).le

end
end Av1324C30aLB.Branched
