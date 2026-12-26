-- The weighted insertion proof extends the cut and sibling constructions
-- of G. Du in RightSpine.lean (Apache-2.0, see NOTICE).
module

public import Av1324C30aLB.SiblingBonus
public import Av1324C30aLB.Extended

/-!
# Weighted transfer for adjacent leaf siblings

Classify interleavings by whether the last two red positions are adjacent
and by their safe spine length. Insert a blue leaf just before one of these
red positions. The two resulting classes are disjoint. A short list of
nonnegative coefficients suffices to combine the insertion inequalities.
-/

@[expose] public section

namespace Av1324C30aLB.SiblingFlow

open SiblingFull
local notation "R" => ENNReal.ofReal

variable {S Sp : PlaneForest} {i : ℕ}
variable {G : PlaneForest → ENNReal} {μ γ δ : ENNReal}

/-- The two insertion cuts coincide in the blue forest for adjacent red slots. -/
def adj (i : ℕ) (p : AdmPair S) : Bool :=
  decide (posFalse p.2.1 i = posFalse p.2.1 (i - 1) + 1)

def cut (i : ℕ) (a : Bool) := if a then i - 1 else i

noncomputable def start (i : ℕ) (a : Bool) (k : ℕ) (p : AdmPair S) : Prop :=
  (a = false ∨ adj i p = true) ∧ k ≤ safe i p

noncomputable def stop (i : ℕ) (a : Bool) (k : ℕ) (p : AdmPair S) : Prop :=
  adj i p = a ∧ safe i p = k + 1 ∧ full i p = k + 1

private lemma cuts_agree (hi : PostLeafSibEmbed S Sp i)
    (p : AdmPair S) (a : Bool) (ha : a = false ∨ adj i p = true) :
    safe (cut i a) p = safe i p ∧ full (cut i a) p = full i p := by
  cases a with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have h := ha.resolve_left (by decide)
    simp only [adj, decide_eq_true_eq] at h
    let w := p.2.1
    have ib : i - 1 < w.count false := by
      rw [show w.count false = S.size from p.2.2.2.1]
      have := hi.hk_pos
      have := hi.hk
      omega
    have e := count_true_take_eq_of_getElem_false
      (posFalse_lt_length w _ ib) (getElem_posFalse w _ ib)
    unfold safe full
    rw [h]
    refine ⟨safeSpineLen_eq_at_leaf_sib p.2.2 hi.hk_pos hi.hk rfl hi.sib_no_desc, ?_⟩
    exact congrArg (cutSpineLen p.1) e.symm

private lemma disjoint_slot (hi : PostLeafSibEmbed S Sp i)
    {k : ℕ} (p : AdmPair S) (h : k ≤ safe i p) :
    let r := k + 1
    let w := p.2.1
    let wp := (mapStep1 i r p.1 w).2
    posFalse wp (i - 1) + 1 ≠ posFalse wp i := by
  intro r w wp
  have hr : r ≤ 1 + safeSpineLen p.1 S w (posFalse w i) := by
    change k + 1 ≤ 1 + safe i p
    omega
  have hadm := mapStep1_admissible p.2.2 (by omega : 1 ≤ r) hr
  have hc : wp.count false = S.size := hadm.2.1
  have ib : i - 1 < wp.count false := by
    rw [hc]
    have := hi.hk_pos
    have := hi.hk
    omega
  have hp := (mapStep1_props hi.hk p.2.2 (by omega : 1 ≤ r) hr).2.1
  intro h1
  have e : posFalse wp (i - 1) = posFalse wp i - 1 := by omega
  have hf := getElem_posFalse wp (i - 1) ib
  simp only [e] at hf
  exact Bool.noConfusion (hf.symm.trans hp)

lemma insert_bound (hi : PostLeafSibEmbed S Sp i)
    {δ : ENNReal} (hγ : γ = 1 + δ)
    (h0 : ∀ U V, IsLeafAdd U V → μ * G U ≤ G V)
    (h1 : ∀ U V, IsLeafSiblingAdd U V → γ * μ * G U ≤ G V)
    (z : ENNReal) (a : Bool) (k : ℕ) :
    z * μ * subWeight z G S (start i a k) +
      z * μ * δ * subWeight z G S (stop i a k) ≤ subWeight z G S (stop i a k) := by
  let j := cut i a
  have hj : j ≤ S.size := by
    cases a <;> simp [j, cut] <;> have := hi.hk <;> omega
  let D := { p : AdmPair S // start i a k p }
  let C := { p : AdmPair S // stop i a k p }
  have feasible (p : D) : k + 1 ≤ 1 + safe j p.1 := by
    rw [(cuts_agree hi p.1 a p.2.1).1]
    have := p.2.2
    omega
  have mr (_p : D) : 1 ≤ k + 1 := by omega
  let φ : D → C := fun p =>
    let x := p.val
    let V := mapStep1 j (k+1) x.1 x.2.1
    let y : AdmPair S := ⟨V.1, ⟨V.2, mapStep1_admissible x.2.2 (mr p) (feasible p)⟩⟩
    have hy : adj i y = a := by
      cases a with
      | false =>
        simp only [adj, decide_eq_false_iff_not]
        exact (disjoint_slot hi x p.2.2).symm
      | true =>
        have hx : adj i x = true := p.2.1.resolve_left (by decide)
        simp only [adj, decide_eq_true_eq] at hx ⊢
        have hpos : k + 1 ≤ 1 + safe i x := by have := p.2.2; change k + 1 ≤ 1 + safe i p.1; omega
        exact (mapStep0_props hi x.2.2 hx (mr p) hpos).2.1
    have he := cuts_agree hi y a (by rw [hy]; cases a <;> simp)
    have he' : safe j y = k+1 ∧ full j y = k+1 :=
      (mapStep1_props hj x.2.2 (mr p) (feasible p)).2.2
    ⟨y, hy, he.1.symm.trans he'.1, he.2.symm.trans he'.2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨⟨U, ⟨w, hw⟩⟩, hu⟩ ⟨⟨V, ⟨v, hv⟩⟩, hv'⟩ he
    have hprod : mapStep1 j (k+1) U w = mapStep1 j (k+1) V v :=
      Prod.ext (congrArg (fun x : C => x.1.1) he) (congrArg (fun x : C => x.1.2.1) he)
    have fu := feasible ⟨⟨U, ⟨w, hw⟩⟩, hu⟩
    have fv := feasible ⟨⟨V, ⟨v, hv⟩⟩, hv'⟩
    rcases mapStep1_injective hj (by omega) hw hv fu fv hprod with ⟨rfl,rfl⟩
    rfl
  let mass : AdmPair S → ENNReal := fun p => z ^ p.1.size * G p.1
  let extra : D → ENNReal := fun p =>
    if full j p.1 = k+1 then z * μ * δ * mass p.1 else 0
  have lower : z * μ * δ * subWeight z G S (stop i a k) ≤ ∑' p : D, extra p := by
    have ok (p : C) : a = false ∨ adj i p.val = true := by rw [p.2.1]; cases a <;> simp
    let inc : C → D := fun p => ⟨p.1, ok p, (Nat.le_succ _).trans p.2.2.1.ge⟩
    have inj : Function.Injective inc := fun x y he =>
      Subtype.ext (congrArg (fun p : D => p.1) he)
    unfold subWeight
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum_of_inj inc inj _ _ ?_
    intro p
    have hfull : full j p.1 = k + 1 := (cuts_agree hi p.1 a (ok p)).2.trans p.2.2.2
    simp only [extra, inc, hfull, ↓reduceIte]
    exact le_rfl
  change z * μ * (∑' p : D, mass p.1) + _ ≤ ∑' p : C, mass p.1
  rw [← ENNReal.tsum_mul_left]
  refine (add_le_add (le_refl _) lower).trans ?_
  rw [← tsum_add]
  refine tsum_le_tsum_of_inj φ hinj _ _ ?_
  intro p
  let U := p.1.1
  let w := p.1.2.1
  let u := (w.take (posFalse w j)).count true
  have hu : u ≤ U.size := by
    have hv := count_take_mono true w (posFalse_le_length w j)
    rw [List.take_length] at hv
    exact hv.trans_eq p.1.2.2.1
  have hk : k + 1 ≤ 1 + cutSpineLen U u :=
    (feasible p).trans (Nat.add_le_add_left (safeSpineLen_le_cutSpineLen U S w (posFalse w j)) 1)
  let V := attachAtCut U u (leafStepAs (k+1))
  have hsz : V.size = U.size + 1 := by
    dsimp only [V]
    rw [size_attachAtCut U u _ hu (by rw [leafStepAs_length (by omega)]; exact hk),
      totalSize_leafStepAs]
  change z * μ * (z ^ U.size * G U) +
    (if full j p.1 = k+1 then z * μ * δ * (z ^ U.size * G U) else 0) ≤ z ^ V.size * G V
  rw [hsz, pow_succ']
  split_ifs with hc
  · have hG := h1 U V (next_slot U u k hu hc)
    calc
      _ = z * z ^ U.size * (γ * μ * G U) := by rw [hγ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG zero_le
  · have hG := h0 U V (isLeafAdd_attachAtCut_leafStep U u _ hu (by omega) hk)
    calc
      _ = z * z ^ U.size * (μ * G U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG zero_le


/-- Forest attachments, with a sibling bonus at a fully safe cut and one
extra interleaving at a zero-length cut immediately after a blue vertex. -/
noncomputable def gain (F D : ℝ) (a : Bool) (j c : ℕ) : ℝ :=
  F ^ (j + 1) + (if 0 < j ∧ c = j then D * F ^ (j-1) else 0) +
    (if a = false ∧ j = 0 then 1 else 0)

lemma gain_nonneg {F D : ℝ} (hF : 0 ≤ F) (hD : 0 ≤ D) (a : Bool) (j c : ℕ) :
    0 ≤ gain F D a j c := by
  unfold gain
  split_ifs <;> positivity

private lemma gap (hi : PostLeafSibEmbed S Sp i)
    (p : AdmPair S) (ha : adj i p = false) :
    posFalse p.2.1 (i-1) + 1 < posFalse p.2.1 i := by
  have hpos := hi.hk_pos
  have h := posFalse_strictMono p.2.1 (show i-1 < i by omega) (by rw [p.2.2.2.1]; exact hi.hk)
  simp only [adj, decide_eq_false_iff_not] at ha
  omega

lemma reward (hi : PostLeafSibEmbed S Sp i)
    (hγ : γ = 1 + δ)
    (h0 : ∀ U V, IsLeafAdd U V → μ * G U ≤ G V)
    (h1 : ∀ U V, IsLeafSiblingAdd U V → γ * μ * G U ≤ G V)
    (z : ENNReal) {F D : ℝ} (hf : 0 ≤ F) (hd : 0 ≤ D)
    (hF : R F ≤ bfsForestSum (z * μ) γ)
    (hD : R D ≤ bonus (z * μ) γ δ) :
    (∑' p : AdmPair S, R (gain F D (adj i p) (safe i p) (full i p)) *
      (z ^ p.1.size * G p.1)) ≤ T_op z G Sp := by
  let A := Σ p : AdmPair S, { As : List PlaneForest // As.length = 1 + safe i p }
  let B := {p : AdmPair S // adj i p = false ∧ safe i p = 0}
  let φ : A → AdmPair Sp := fun ⟨⟨U, ⟨w, hw⟩⟩, ⟨As, hAs⟩⟩ =>
    ⟨(mapAttach i U w As).1, ⟨(mapAttach i U w As).2,
      mapAttach_admissible hi.toPostLeafEmbed hw hAs.le⟩⟩
  let ψ : B → AdmPair Sp := fun p =>
    let x := mapB0 i p.1.1 p.1.2.1 []
    ⟨x.1, ⟨x.2, mapB0_admissible hi p.1.2.2 (gap hi p.1 p.2.1)⟩⟩
  have hinj : Function.Injective φ := by
    rintro ⟨⟨U, ⟨w, hw⟩⟩, ⟨As, hAs⟩⟩ ⟨⟨V, ⟨v, hv⟩⟩, ⟨Bs, hBs⟩⟩ he
    have h : mapAttach i U w As = mapAttach i V v Bs :=
      Prod.ext (congrArg Sigma.fst he) (congrArg (fun p : AdmPair Sp => p.2.1) he)
    rcases mapAttach_injective hi.hk hw hv hAs hBs h with ⟨rfl,rfl,rfl⟩
    rfl
  have hinj' : Function.Injective ψ := by
    rintro ⟨⟨U, ⟨w, hw⟩⟩, hx⟩ ⟨⟨V, ⟨v, hv⟩⟩, hy⟩ he
    have h : mapB0 i U w [] = mapB0 i V v [] :=
      Prod.ext (congrArg Sigma.fst he) (congrArg (fun p : AdmPair Sp => p.2.1) he)
    rcases mapB0_injective hi hw hv (gap hi ⟨U, w, hw⟩ hx.1) (gap hi ⟨V, v, hv⟩ hy.1) h with
      ⟨rfl,rfl,_⟩
    rfl
  have disj (x : A) (y : B) : φ x ≠ ψ y := by
    intro he
    exact mapAttach_disjoint_mapB0 (As := x.2.1) (A1 := []) hi x.1.2.2 y.1.2.2
      x.2.2.le (gap hi y.1 y.2.1) y.2.2
      (Prod.ext (congrArg Sigma.fst he) (congrArg (fun p : AdmPair Sp => p.2.1) he))
  let mass := fun p : AdmPair S => z ^ p.1.size * G p.1
  let base := fun x : A => z ^ (φ x).1.size * G (φ x).1
  have extra (y : B) : (ψ y).1 = y.1.1 :=
    attachAtCut_replicate_nil y.1.1 ((y.1.2.1.take (posFalse y.1.2.1 i - 1)).count true) 1
  refine le_trans ?_ (tsum_add_tsum_le_of_disjoint φ ψ hinj hinj' disj
    base (fun y => mass y.1) (fun p => z ^ p.1.size * G p.1)
    (fun _ => le_rfl) (fun y => by rw [extra]))
  have e : (∑' y : B, mass y.1) =
      ∑' p : AdmPair S, if adj i p = false ∧ safe i p = 0 then mass p else 0 := by
    refine (tsum_subtype { p : AdmPair S | adj i p = false ∧ safe i p = 0 } mass).trans ?_
    apply tsum_congr
    intro p
    by_cases hp : adj i p = false ∧ safe i p = 0
    · simp only [Set.indicator, Set.mem_ofPred_eq, hp]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hp, ↓reduceIte]
  rw [tsum_sigma' base, e, ← tsum_add]
  apply tsum_le_tsum
  intro p
  let j := safe i p
  let c := full i p
  let k := (p.2.1.take (posFalse p.2.1 i)).count true
  have hk : k ≤ p.1.size := by
    have h := count_take_mono true p.2.1 (posFalse_le_length p.2.1 i)
    rw [List.take_length, p.2.2.1] at h
    exact h
  have hcut := at_cut hγ h0 h1 z p.1 k j hk
    (safeSpineLen_le_cutSpineLen p.1 S p.2.1 (posFalse p.2.1 i))
  refine le_trans ?_ (add_le_add hcut (le_refl _))
  dsimp only [gain]
  rw [ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity),
      ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity), add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [ENNReal.ofReal_pow hf]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left hF _) zero_le
  · by_cases h : 0 < j ∧ c = j
    · simp only [j, c, full] at h
      simp only [j, k, full, h, true_and, ↓reduceIte, ENNReal.ofReal_mul hd, ENNReal.ofReal_pow hf]
      exact mul_le_mul_of_nonneg_right (mul_le_mul' hD (pow_le_pow_left hF _)) zero_le
    · simp only [j, c] at h
      simp only [h, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  · split_ifs <;> simp [mass]

end Av1324C30aLB.SiblingFlow
