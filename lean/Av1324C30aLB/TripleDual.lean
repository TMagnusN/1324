module

public import Av1324C30aLB.FlowDual
public import Av1324C30aLB.Swap

/-!
# Transfer for the third consecutive sibling

The usual two insertion positions give the first set of prices. If the
last red gap is empty, deleting one of the two leaves identifies these
words with interleavings for one fewer sibling. The same two-position
estimate applies to that family and supplies an additional class of prices.
-/

@[expose] public section

namespace Av1324C30aLB.Triple
open SiblingFlow SiblingFull
local notation "R" => ENNReal.ofReal

variable {S V T : PlaneForest} {i n : ℕ} {G : PlaneForest → ENNReal}
variable {z μ δ t F D θ : ℝ} {u v : Prices}

noncomputable def charge (f : Test) (u v : Prices) (n : ℕ) (a b : Bool) (j c : ℕ) :=
  pay f u n a j c + if a then pay f v n b j c else 0

noncomputable def debit (a : Bool) (j : ℕ) : ℝ :=
  if a = false ∧ j = 0 then 1/2 else 0

noncomputable def credit (a b : Bool) (j : ℕ) : ℝ :=
  if a = true ∧ b = false ∧ j = 0 then 1/2 else 0

def Covers (u v : Prices) (n : ℕ) (F D t θ : ℝ) : Prop :=
  ∀ a b : Bool, ∀ j : Fin (n+1),
    θ + charge target u v n a b j j + debit a j ≤
      gain F D a j j + t * charge source u v n a b j j + credit a b j

private lemma charge_nn (hu : ∀ b k, 0 ≤ u b k) (hv : ∀ b k, 0 ≤ v b k)
    (f : Test) (n : ℕ) (a b : Bool) (j c : ℕ) : 0 ≤ charge f u v n a b j c := by
  unfold charge
  exact add_nonneg (pay_nn hu _ _ _ _ _) (by split <;> first | exact pay_nn hv _ _ _ _ _ | exact le_rfl)

private lemma expand (hf : 1 ≤ F) (hd : 0 ≤ D) (ht : 0 ≤ t)
    (hθ : θ ≤ F ^ 2) (hu : ∀ b k, 0 ≤ u b k) (hv : ∀ b k, 0 ≤ v b k)
    (hc : Covers u v n F D t θ) (a b : Bool) (j c : ℕ) :
    θ + charge target u v n a b j c + debit a j ≤
      gain F D a j c + t * charge source u v n a b j c + credit a b j := by
  have empty (j c : ℕ) (zero : j = 0 ∨ j ≠ c ∨ n < j) :
      charge target u v n a b j c = 0 := by
    have he (w : Prices) (a : Bool) : pay target w n a j c = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hl := Finset.mem_range.mp hk
      have h : ¬(j = k+1 ∧ c = k+1) := by omega
      simp [part, target, h]
    simp [charge, he]
  by_cases zero : j = 0
  · subst j
    have hs : charge source u v n a b 0 c = charge source u v n a b 0 0 := rfl
    have h := hc a b ⟨0, by omega⟩
    change θ + charge target u v n a b 0 0 + debit a 0 ≤ gain F D a 0 0 +
      t * charge source u v n a b 0 0 + credit a b 0 at h
    rw [empty 0 c (.inl rfl), hs]
    rw [empty 0 0 (.inl rfl)] at h
    simpa only [gain, lt_self_iff_false, false_and, ↓reduceIte] using h
  by_cases active : j = c ∧ j ≤ n
  · rw [← active.1]
    exact hc a b ⟨j, by omega⟩
  rw [empty j c (by omega)]
  simp only [debit, credit, zero, and_false, ↓reduceIte, add_zero]
  refine hθ.trans ((pow_le_pow_right₀ hf (show 2 ≤ j+1 by omega)).trans ?_)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg ht (charge_nn hu hv _ _ _ _ _ _))
  unfold gain
  have hf0 : 0 ≤ F := zero_le_one.trans hf
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_ <;> split_ifs <;> positivity

private noncomputable def volume (z : ℝ) (G : PlaneForest → ENNReal)
    (f : AdmPair S → ℝ) : ENNReal :=
  ∑' p : AdmPair S, R (f p) * (R z ^ p.1.size * G p.1)

private lemma volume_add {f g : AdmPair S → ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    volume z G (fun p => f p + g p) = volume z G f + volume z G g := by
  unfold volume
  rw [← tsum_add]
  apply tsum_congr
  intro p
  dsimp only
  rw [ENNReal.ofReal_add (hf p) (hg p), add_mul]

private lemma volume_mul {f : AdmPair S → ℝ} (ht : 0 ≤ t) :
    volume z G (fun p => t * f p) = R t * volume z G f := by
  unfold volume
  simp_rw [ENNReal.ofReal_mul ht, mul_assoc, ENNReal.tsum_mul_left]

private lemma volume_indicator (z : ℝ) (G : PlaneForest → ENNReal)
    (P : AdmPair S → Prop) [DecidablePred P] (r : ℝ) :
    volume z G (fun p => if P p then r else 0) = R r * subWeight (R z) G S P := by
  let m := fun p : AdmPair S => R z ^ p.1.size * G p.1
  have h : subWeight (R z) G S P = ∑' p, {x | P x}.indicator m p :=
    tsum_subtype {x | P x} m
  rw [volume, h, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  by_cases hp : P p <;> simp [Set.indicator, hp, m]

private lemma move_left (hi : PostLeafSibEmbed S V i)
    (z : ℝ) (G : PlaneForest → ENNReal) (f : Bool → ℕ → ℕ → ℝ) :
    volume z G (fun p : AdmPair V => if adj (i+1) p then
      f (adj i p) (safe (i+1) p) (full (i+1) p) else 0) =
    volume z G (fun p : AdmPair S => f (adj i p) (safe i p) (full i p)) := by
  let A := { p : AdmPair V | adj (i+1) p = true }
  let φ : AdmPair S → A := fun p => ⟨Twin.place hi p, (Twin.place_same hi p).1⟩
  have hi' : Function.Injective φ :=
    fun p q h => Twin.inj_place hi (congrArg Subtype.val h)
  have hs : Function.Surjective φ := by
    intro q
    obtain ⟨p, hp, _⟩ := Twin.unplace hi q.val q.property
    exact ⟨p, Subtype.ext hp⟩
  let e := Equiv.ofBijective φ ⟨hi', hs⟩
  let m := fun p : AdmPair V =>
    R (f (adj i p) (safe (i+1) p) (full (i+1) p)) * (R z ^ p.1.size * G p.1)
  calc
    _ = ∑' p, A.indicator m p := by
      apply tsum_congr
      intro p
      cases h : adj (i+1) p <;> simp [A, Set.indicator, h, m]
    _ = ∑' p : A, m p := (tsum_subtype A m).symm
    _ = _ := by
      rw [← Equiv.tsum_eq e]
      apply tsum_congr
      intro p
      change m (Twin.place hi p) = _
      dsimp only [m]
      rw [Twin.place_adj, (Twin.place_same hi p).2, Twin.place_full]
      rfl

private lemma split (hi : PostLeafSibEmbed S V i)
    (z : ℝ) (G : PlaneForest → ENNReal) (f : Test)
    (hu : ∀ b k, 0 ≤ u b k) (hv : ∀ b k, 0 ≤ v b k) (n : ℕ) :
    volume z G (fun p : AdmPair V => charge f u v n
      (adj (i+1) p) (adj i p) (safe (i+1) p) (full (i+1) p)) =
    volume z G (fun p : AdmPair V => pay f u n (adj (i+1) p) (safe (i+1) p) (full (i+1) p)) +
    volume z G (fun p : AdmPair S => pay f v n (adj i p) (safe i p) (full i p)) := by
  unfold charge
  rw [volume_add, move_left hi]
  · intro p; exact pay_nn hu _ _ _ _ _
  · intro p; split <;> first | exact pay_nn hv _ _ _ _ _ | exact le_rfl


private lemma pay_finite (hne : T_op (R z) G S ≠ ⊤) (i : ℕ)
    (hw : ∀ b k, 0 ≤ u b k) (n : ℕ) :
    volume z G (fun p : AdmPair S => pay target u n (adj i p) (safe i p) (full i p)) ≠ ⊤ := by
  rw [volume, pay_id z G S i target hw]
  refine ENNReal.sum_ne_top.mpr fun k _ => ENNReal.add_ne_top.mpr ⟨?_, ?_⟩ <;>
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_sub hne _)

theorem bound (hi : PostLeafSibEmbed S V i) (hi₂ : PostLeafSibEmbed V T (i+1))
    (hz : 0 < z) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (ht : 0 ≤ t) (hden : 0 < 1 - z * μ * δ)
    (htop : t ≤ z * μ / (1 - z * μ * δ))
    (h0 : ∀ U U', IsLeafAdd U U' → R μ * G U ≤ G U')
    (h1 : ∀ U U', IsLeafSiblingAdd U U' → (1 + R δ) * R μ * G U ≤ G U')
    (hne : T_op (R z) G V ≠ ⊤)
    (hf : 1 ≤ F) (hd : 0 ≤ D)
    (hF : R F ≤ bfsForestSum (R z * R μ) (1 + R δ))
    (hD : R D ≤ bonus (R z * R μ) (1 + R δ) (R δ))
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ F ^ 2)
    (hu : ∀ b k, 0 ≤ u b k) (hv : ∀ b k, 0 ≤ v b k)
    (hc : Covers u v n F D t θ) :
    R θ * T_op (R z) G V ≤ T_op (R z) G T := by
  have hsn : T_op (R z) G S ≠ ⊤ :=
    ne_top_of_le_ne_top hne (tsum_le_tsum_of_inj (Twin.place hi) (Twin.inj_place hi)
      _ _ (fun _ => le_rfl))
  let j := i+1
  let fees (f : Test) (p : AdmPair V) :=
    charge f u v n (adj j p) (adj i p) (safe j p) (full j p)
  let out (p : AdmPair V) := debit (adj j p) (safe j p)
  let add (p : AdmPair V) := credit (adj j p) (adj i p) (safe j p)
  let earned (p : AdmPair V) := gain F D (adj j p) (safe j p) (full j p)
  have hn (f : Test) (p : AdmPair V) : 0 ≤ fees f p := charge_nn hu hv f _ _ _ _ _
  have he (p : AdmPair V) : 0 ≤ earned p := gain_nonneg (zero_le_one.trans hf) hd _ _ _
  have ho (p : AdmPair V) : 0 ≤ out p := by unfold out debit; split <;> norm_num
  have ha (p : AdmPair V) : 0 ≤ add p := by unfold add credit; split <;> norm_num
  have hp : R t * volume z G (fees source) ≤ volume z G (fees target) := by
    dsimp only [fees, j]
    rw [split hi z G source hu hv, split hi z G target hu hv, mul_add]
    exact add_le_add
      (combine hi₂ hz hμ hδ ht hden htop h0 h1 hne hu n)
      (combine hi hz hμ hδ ht hden htop h0 h1 hsn hv n)
  have htarg : volume z G (fees target) ≠ ⊤ := by
    dsimp only [fees, j]
    rw [split hi z G target hu hv]
    exact ENNReal.add_ne_top.mpr ⟨pay_finite hne _ hu n, pay_finite hsn _ hv n⟩
  have hmove : volume z G add ≤ volume z G out := by
    dsimp only [add, out, debit, credit, j]
    rw [volume_indicator, volume_indicator]
    exact mul_le_mul_of_nonneg_left (Twin.swap hi _ _) zero_le
  have hout : volume z G out ≠ ⊤ := by
    dsimp only [out, debit]
    rw [volume_indicator]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_sub hne _)
  have hgain : volume z G earned ≤ T_op (R z) G T :=
    reward hi₂ rfl h0 h1 (R z) (zero_le_one.trans hf) hd hF hD
  have hpoint :
      volume z G (fun p => θ + fees target p + out p) ≤
        volume z G (fun p => earned p + t * fees source p + add p) := by
    apply tsum_le_tsum
    intro p
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (expand hf hd ht hθ hu hv hc _ _ _ _)) zero_le
  rw [volume_add (fun p => add_nonneg hθ0 (hn target p)) ho,
    volume_add (fun _ => hθ0) (hn target),
    volume_add (fun p => add_nonneg (he p) (mul_nonneg ht (hn source p))) ha,
    volume_add he (fun p => mul_nonneg ht (hn source p)), volume_mul ht] at hpoint
  have hfixed : volume z G (fun _ : AdmPair V => θ) = R θ * T_op (R z) G V := by
    rw [volume, ENNReal.tsum_mul_left]; rfl
  rw [hfixed] at hpoint
  exact ENNReal.le_of_add_le_add_right htarg
    (ENNReal.le_of_add_le_add_right hout
      (hpoint.trans (add_le_add (add_le_add hgain hp) hmove)))

end Av1324C30aLB.Triple
