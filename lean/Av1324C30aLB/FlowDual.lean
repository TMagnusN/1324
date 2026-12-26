module

public import Av1324C30aLB.WeightedSibling

/-!
# Finite nonnegative combinations of sibling insertion inequalities

For each interleaving, charge a coefficient for each slot whose insertion
can produce it. The weights for all available insertions pay for those
charges. A pointwise check on the short spines therefore gives a uniform
lower bound. Longer spines already give enough forest attachments.
-/

@[expose] public section

namespace Av1324C30aLB.SiblingFlow
open SiblingFull
local notation "R" => ENNReal.ofReal

variable {S Sp : PlaneForest} {i : ℕ} {G : PlaneForest → ENNReal}
variable {z μ δ t F D θ : ℝ}

lemma finite_sub {x : ENNReal} (h : T_op x G S ≠ ⊤) (P : AdmPair S → Prop) :
    subWeight x G S P ≠ ⊤ := by
  refine ne_top_of_le_ne_top h ?_
  exact tsum_le_tsum_of_inj (fun p : { p : AdmPair S // P p } => p.1)
    Subtype.val_injective _ _ (fun _ => le_rfl)

private lemma effective (hi : PostLeafSibEmbed S Sp i)
    (hz : 0 < z) (hμ : 0 < μ) (hd : 0 ≤ δ)
    (ht : 0 ≤ t) (hden : 0 < 1 - z * μ * δ)
    (htop : t ≤ z * μ / (1 - z * μ * δ))
    (h0 : ∀ U V, IsLeafAdd U V → R μ * G U ≤ G V)
    (h1 : ∀ U V, IsLeafSiblingAdd U V → (1 + R δ) * R μ * G U ≤ G V)
    (hne : T_op (R z) G S ≠ ⊤) (a : Bool) (k : ℕ) :
    R t * subWeight (R z) G S (start i a k) ≤ subWeight (R z) G S (stop i a k) := by
  have hs := finite_sub hne (start i a k)
  have he := finite_sub hne (stop i a k)
  have row := insert_bound (δ := R δ) hi rfl h0 h1 (R z) a k
  have h := ENNReal.toReal_mono he row
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hs)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) he)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hz.le, ENNReal.toReal_ofReal hμ.le,
    ENNReal.toReal_ofReal hd] at h
  rw [← ENNReal.ofReal_toReal hs, ← ENNReal.ofReal_toReal he, ← ENNReal.ofReal_mul ht]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right htop ENNReal.toReal_nonneg).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith

/-- The first two arguments select the cut and slot, the others determine
the observed interleaving's class, safe length and cut length. -/
abbrev Test := Bool → ℕ → Bool → ℕ → ℕ → Bool

def source : Test :=
  fun b k a j _ => decide ((b = false ∨ a = true) ∧ k ≤ j)

def target : Test :=
  fun b k a j c => decide (a = b ∧ j = k + 1 ∧ c = k + 1)

abbrev Prices := Bool → ℕ → ℝ

noncomputable def part (f : Test) (w : Prices) (b : Bool) (k : ℕ) (a : Bool) (j c : ℕ) :=
  if f b k a j c then w b k else 0

noncomputable def pay (f : Test) (w : Prices) (n : ℕ) (a : Bool) (j c : ℕ) :=
  ∑ k ∈ Finset.range n, (part f w true k a j c + part f w false k a j c)

variable {w : Prices}

lemma part_nn (hw : ∀ b k, 0 ≤ w b k) (f : Test) (b k a j c) :
    0 ≤ part f w b k a j c := by
  unfold part
  split <;> first | exact hw b k | exact le_rfl

lemma pay_nn (hw : ∀ b k, 0 ≤ w b k) (f : Test) (n a j c) :
    0 ≤ pay f w n a j c :=
  Finset.sum_nonneg fun _ _ => add_nonneg (part_nn hw _ _ _ _ _ _) (part_nn hw _ _ _ _ _ _)

noncomputable def row (z : ℝ) (G : PlaneForest → ENNReal) (S : PlaneForest)
    (i : ℕ) (f : Test) (w : Prices) (b : Bool) (k : ℕ) :=
  R (w b k) * subWeight (R z) G S (fun p => f b k (adj i p) (safe i p) (full i p))

private lemma row_id (z : ℝ) (G : PlaneForest → ENNReal) (S : PlaneForest)
    (i : ℕ) (f : Test) (w : Prices) (b : Bool) (k : ℕ) :
    (∑' p : AdmPair S, R (part f w b k (adj i p) (safe i p) (full i p)) *
      (R z ^ p.1.size * G p.1)) = row z G S i f w b k := by
  let u : AdmPair S → ENNReal := fun p => R z ^ p.1.size * G p.1
  let s := {p : AdmPair S | f b k (adj i p) (safe i p) (full i p) = true}
  have e : subWeight (R z) G S (fun p => f b k (adj i p) (safe i p) (full i p)) =
      ∑' p, s.indicator u p := tsum_subtype s u
  rw [row, e, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  by_cases h : f b k (adj i p) (safe i p) (full i p) = true <;>
    simp [part, s, u, h, Set.indicator]

lemma pay_id (z : ℝ) (G : PlaneForest → ENNReal) (S : PlaneForest)
    (i : ℕ) (f : Test) (hw : ∀ b k, 0 ≤ w b k) (n : ℕ) :
    (∑' p : AdmPair S, R (pay f w n (adj i p) (safe i p) (full i p)) *
      (R z ^ p.1.size * G p.1)) =
    ∑ k ∈ Finset.range n, (row z G S i f w true k + row z G S i f w false k) := by
  induction n with
  | zero => simp [pay]
  | succ n ih =>
    have step (p : AdmPair S) :
        R (pay f w (n+1) (adj i p) (safe i p) (full i p)) =
        R (pay f w n (adj i p) (safe i p) (full i p)) +
          (R (part f w true n (adj i p) (safe i p) (full i p)) +
          R (part f w false n (adj i p) (safe i p) (full i p))) := by
      rw [← ENNReal.ofReal_add (part_nn hw _ _ _ _ _ _) (part_nn hw _ _ _ _ _ _),
        ← ENNReal.ofReal_add (pay_nn hw _ _ _ _ _)
          (add_nonneg (part_nn hw _ _ _ _ _ _) (part_nn hw _ _ _ _ _ _))]
      rw [pay, Finset.sum_range_succ, pay]
    simp_rw [step, add_mul, tsum_add, ih, row_id]
    rw [Finset.sum_range_succ]

lemma combine (hi : PostLeafSibEmbed S Sp i)
    (hz : 0 < z) (hμ : 0 < μ) (hd : 0 ≤ δ)
    (ht : 0 ≤ t) (hden : 0 < 1 - z * μ * δ)
    (htop : t ≤ z * μ / (1 - z * μ * δ))
    (h0 : ∀ U V, IsLeafAdd U V → R μ * G U ≤ G V)
    (h1 : ∀ U V, IsLeafSiblingAdd U V → (1 + R δ) * R μ * G U ≤ G V)
    (hne : T_op (R z) G S ≠ ⊤) (hw : ∀ b k, 0 ≤ w b k) (n : ℕ) :
    R t * (∑' p : AdmPair S, R (pay source w n (adj i p) (safe i p) (full i p)) *
      (R z ^ p.1.size * G p.1)) ≤
      (∑' p : AdmPair S, R (pay target w n (adj i p) (safe i p) (full i p)) *
        (R z ^ p.1.size * G p.1)) := by
  have transfer (b : Bool) (k : ℕ) :
      R t * row z G S i source w b k ≤ row z G S i target w b k := by
    rw [row, row, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [source, target, decide_eq_true_eq]
    exact effective hi hz hμ hd ht hden htop h0 h1 hne b k
  rw [pay_id z G S i source hw, pay_id z G S i target hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_add]
  exact add_le_add (transfer true _) (transfer false _)


/-- The only nontrivial checks occur at a full spine no longer than
the finite list of coefficients. -/
def Covers (w : Prices) (n : ℕ) (F D t θ : ℝ) : Prop :=
  ∀ a : Bool, ∀ j : Fin (n+1),
    θ + pay target w n a j j ≤ gain F D a j j + t * pay source w n a j j

lemma expand {n : ℕ} (hf : 1 ≤ F) (hd : 0 ≤ D) (ht : 0 ≤ t)
    (hθ : θ ≤ F ^ 2) (hw : ∀ b k, 0 ≤ w b k)
    (hc : Covers w n F D t θ) (a : Bool) (j c : ℕ) :
    θ + pay target w n a j c ≤ gain F D a j c + t * pay source w n a j c := by
  have ht0 (j c : ℕ) (zero : j = 0 ∨ j ≠ c ∨ n < j) : pay target w n a j c = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hl := Finset.mem_range.mp hk
    have h : ¬(j = k+1 ∧ c = k+1) := by omega
    simp [part, target, h]
  by_cases zero : j = 0
  · subst j
    have hs : pay source w n a 0 c = pay source w n a 0 0 := rfl
    have h := hc a ⟨0, by omega⟩
    change θ + pay target w n a 0 0 ≤ gain F D a 0 0 + t * pay source w n a 0 0 at h
    rw [ht0 0 c (.inl rfl), hs]
    rw [ht0 0 0 (.inl rfl)] at h
    simpa only [gain, lt_self_iff_false, false_and, ↓reduceIte] using h
  by_cases active : j = c ∧ j ≤ n
  · rw [← active.1]
    exact hc a ⟨j, by omega⟩
  rw [ht0 j c (by omega), add_zero]
  refine hθ.trans ((pow_le_pow_right₀ hf (show 2 ≤ j+1 by omega)).trans ?_)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg ht (pay_nn hw _ _ _ _ _))
  unfold gain
  have hf0 : 0 ≤ F := zero_le_one.trans hf
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_ <;> split_ifs <;> positivity

theorem bound (hi : PostLeafSibEmbed S Sp i)
    (hz : 0 < z) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (ht : 0 ≤ t) (hden : 0 < 1 - z * μ * δ)
    (htop : t ≤ z * μ / (1 - z * μ * δ))
    (h0 : ∀ U V, IsLeafAdd U V → R μ * G U ≤ G V)
    (h1 : ∀ U V, IsLeafSiblingAdd U V → (1 + R δ) * R μ * G U ≤ G V)
    (hne : T_op (R z) G S ≠ ⊤)
    (hf : 1 ≤ F) (hd : 0 ≤ D)
    (hF : R F ≤ bfsForestSum (R z * R μ) (1 + R δ))
    (hD : R D ≤ bonus (R z * R μ) (1 + R δ) (R δ))
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ F ^ 2)
    (hw : ∀ b k, 0 ≤ w b k) {n : ℕ}
    (hc : Covers w n F D t θ) :
    R θ * T_op (R z) G S ≤ T_op (R z) G Sp := by
  let m := fun p : AdmPair S => R z ^ p.1.size * G p.1
  let cost := fun p : AdmPair S => R (pay target w n (adj i p) (safe i p) (full i p)) * m p
  have cost_ne : (∑' p, cost p) ≠ ⊤ := by
    unfold cost m
    rw [pay_id z G S i target hw]
    refine ENNReal.sum_ne_top.mpr fun k _ => ENNReal.add_ne_top.mpr ⟨?_, ?_⟩ <;>
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_sub hne _)
  have hpaid := combine hi hz hμ hδ ht hden htop h0 h1 hne hw n
  have hf0 : 0 ≤ F := zero_le_one.trans hf
  have hgain := reward hi rfl h0 h1 (R z) hf0 hd hF hD
  apply ENNReal.le_of_add_le_add_right cost_ne
  refine le_trans ?_ (add_le_add hgain hpaid)
  change R θ * (∑' p : AdmPair S, m p) + _ ≤ _
  rw [← ENNReal.tsum_mul_left, ← tsum_add, ← ENNReal.tsum_mul_left, ← tsum_add]
  apply tsum_le_tsum
  intro p
  dsimp only [cost, m]
  rw [← add_mul, ← mul_assoc (R t), ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [← ENNReal.ofReal_add hθ0 (pay_nn hw _ _ _ _ _), ← ENNReal.ofReal_mul ht,
      ← ENNReal.ofReal_add (gain_nonneg hf0 hd _ _ _) (mul_nonneg ht (pay_nn hw _ _ _ _ _))]
  exact ENNReal.ofReal_le_ofReal (expand hf hd ht hθ hw hc _ _ _)

end Av1324C30aLB.SiblingFlow
