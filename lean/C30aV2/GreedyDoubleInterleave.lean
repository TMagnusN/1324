-- Excerpt adapted from G. Du, c30a-stanley-wilf-constant at b227b23e26819b0e8fba53c41370b9c02cdedbef.
-- Apache-2.0. Unused material omitted. See C30aV2/LICENSE and NOTICE.
module

public import C30aV2.Defs
public import C30aV2.AscentInjective
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Av1324C30aUB


def greedyRedAux {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ → Finset (Fin n)
  | 0 => ∅
  | v + 1 =>
    let prev := greedyRedAux σ v
    if hv : v < n then
      let x := σ.symm ⟨v, hv⟩
      if ∃ a ∈ prev, ∃ c ∈ prev, a < x ∧ x < c ∧ σ a < σ c then
        prev
      else
        insert x prev
    else
      prev

def greedyRed {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  greedyRedAux σ n

theorem greedyRedAux_sub_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (v : ℕ) {i : Fin n}, i ∈ greedyRedAux σ v → (σ i).val < v
  | 0, _, hi => by simp [greedyRedAux] at hi
  | v + 1, i, hi => by
    unfold greedyRedAux at hi
    dsimp only at hi
    split_ifs at hi with hv hbad
    · exact Nat.lt_succ_of_lt (greedyRedAux_sub_lt σ v hi)
    · rcases Finset.mem_insert.mp hi with rfl | hprev
      · simp
      · exact Nat.lt_succ_of_lt (greedyRedAux_sub_lt σ v hprev)
    · exact Nat.lt_succ_of_lt (greedyRedAux_sub_lt σ v hi)

theorem greedyRedAux_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ {v w : ℕ}, v ≤ w → greedyRedAux σ v ⊆ greedyRedAux σ w := by
  intro v w hvw
  induction hvw with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    intro i hi
    have hm := ih hi
    unfold greedyRedAux
    dsimp only
    split_ifs
    · exact hm
    · exact Finset.mem_insert_of_mem hm
    · exact hm

theorem greedyRedAux_iff_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (v : ℕ), v ≤ n → ∀ {i : Fin n}, (σ i).val < v →
      (i ∈ greedyRedAux σ v ↔ i ∈ greedyRed σ) := by
  intro v hv i hlt
  constructor
  · intro hi; exact greedyRedAux_mono σ hv hi
  · intro hi
    have hdown : ∀ w, v ≤ w → i ∈ greedyRedAux σ w → i ∈ greedyRedAux σ v := by
      intro w hvw
      induction hvw with
      | refl => exact id
      | @step m hvm ih =>
        intro him
        unfold greedyRedAux at him
        dsimp only at him
        split_ifs at him with hm hbad
        · exact ih him
        · rcases Finset.mem_insert.mp him with hi_eq | hprev
          · rw [hi_eq, Equiv.apply_symm_apply] at hlt
            dsimp only at hlt
            have hvm' : v ≤ m := hvm
            omega
          · exact ih hprev
        · exact ih him
    exact hdown n hv hi

theorem not_mem_greedyRed_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∉ greedyRed σ ↔
      ∃ a ∈ greedyRed σ, ∃ c ∈ greedyRed σ, a < i ∧ i < c ∧ σ a < σ c ∧ σ c < σ i := by
  set v := (σ i).val
  have hv : v < n := (σ i).isLt
  have hx : σ.symm ⟨v, hv⟩ = i := by apply σ.injective; simp [v]
  have hiff : i ∈ greedyRed σ ↔ i ∈ greedyRedAux σ (v + 1) :=
    (greedyRedAux_iff_lt σ (v + 1) (by omega) (by omega)).symm
  rw [hiff]
  unfold greedyRedAux
  dsimp only
  simp only [hv, ↓reduceDIte, hx]
  by_cases hbad : ∃ a ∈ greedyRedAux σ v, ∃ c ∈ greedyRedAux σ v, a < i ∧ i < c ∧ σ a < σ c
  · simp only [hbad, ↓reduceIte]
    have hnot : i ∉ greedyRedAux σ v := fun h => by
      have := greedyRedAux_sub_lt σ v h; omega
    simp only [hnot, not_false_eq_true, true_iff]
    rcases hbad with ⟨a, ha, c, hc, hai, hic, hac⟩
    have ha_lt := greedyRedAux_sub_lt σ v ha
    have hc_lt := greedyRedAux_sub_lt σ v hc
    exact ⟨a, (greedyRedAux_iff_lt σ v (by omega) ha_lt).mp ha,
           c, (greedyRedAux_iff_lt σ v (by omega) hc_lt).mp hc,
           hai, hic, hac, hc_lt⟩
  · simp only [hbad, ↓reduceIte]
    simp only [Finset.mem_insert_self, not_true_eq_false, false_iff]
    rintro ⟨a, ha, c, hc, hai, hic, hac, hci⟩
    have ha_lt : (σ a).val < v := lt_trans hac hci
    have hc_lt : (σ c).val < v := hci
    exact hbad ⟨a, (greedyRedAux_iff_lt σ v (by omega) ha_lt).mpr ha,
                c, (greedyRedAux_iff_lt σ v (by omega) hc_lt).mpr hc, hai, hic, hac⟩

theorem greedyRed_avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Avoids132 σ (fun i => i ∈ greedyRed σ) := by
  intro a b c hab hbc ha hb hc ⟨hac, hcb⟩
  exact (not_mem_greedyRed_iff σ b).mpr ⟨a, ha, c, hc, hab, hbc, hac, hcb⟩ hb

theorem no_red_NE_blue {n : ℕ} {σ : Equiv.Perm (Fin n)} (h1324 : Avoids1324 σ)
    {b r : Fin n} (hb : b ∉ greedyRed σ) (hr : r ∈ greedyRed σ) (hbr : b < r) :
    σ r < σ b := by
  by_contra hge
  have hlt : σ b < σ r := lt_of_le_of_ne (not_lt.mp hge) (fun heq => by
    have := σ.injective heq; exact ne_of_lt hbr this)
  rcases (not_mem_greedyRed_iff σ b).mp hb with ⟨a, ha, c, hc, hab, hbc, hac, hcb⟩
  rcases lt_trichotomy c r with hcr | rfl | hrc
  · exact h1324 a b c r hab hbc hcr ⟨hac, hcb, hlt⟩
  · exact not_lt.mpr (le_of_lt hcb) hlt
  · exact greedyRed_avoids132 σ a r c (lt_trans hab hbr) hrc ha hr hc ⟨hac, lt_trans hcb hlt⟩

theorem greedyBlue_avoids213 {n : ℕ} {σ : Equiv.Perm (Fin n)} (h1324 : Avoids1324 σ) :
    Avoids213 σ (fun i => i ∉ greedyRed σ) := by
  intro x y z hxy hyz hx hy hz ⟨hyx, hxz⟩
  rcases (not_mem_greedyRed_iff σ x).mp hx with ⟨a', ha', c', hc', ha'x, hxc', ha'c', hc'x⟩
  rcases lt_trichotomy c' z with hc'z | rfl | hzc'
  · exact h1324 a' x c' z ha'x hxc' hc'z ⟨ha'c', hc'x, hxz⟩
  · exact hz hc'
  · have hc'y : σ c' < σ y := no_red_NE_blue h1324 hy hc' (lt_trans hyz hzc')
    exact h1324 a' x y z ha'x hxy hyz ⟨lt_trans ha'c' hc'y, hyx, hxz⟩

theorem avoids1324_symm {n : ℕ} {π : Equiv.Perm (Fin n)} (h : Avoids1324 π) :
    Avoids1324 π.symm := by
  intro i j k l hij hjk hkl ⟨hik, hkj, hjl⟩
  exact h (π.symm i) (π.symm k) (π.symm j) (π.symm l) hik hkj hjl
    ⟨by simpa using hij, by simpa using hjk, by simpa using hkl⟩

theorem avoids132_image_symm {n : ℕ} {π : Equiv.Perm (Fin n)} {R : Finset (Fin n)}
    (h132 : Avoids132 π (fun i => i ∈ R)) :
    Avoids132 π.symm (fun y => y ∈ R.image π) := by
  intro a b c hab hbc ha hb hc ⟨hac, hcb⟩
  have hmem : ∀ y, y ∈ R.image π → π.symm y ∈ R := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; simpa using hx
  exact h132 (π.symm a) (π.symm c) (π.symm b) hac hcb (hmem a ha) (hmem c hc) (hmem b hb)
    ⟨by simpa using hab, by simpa using hbc⟩

theorem avoids213_image_symm {n : ℕ} {π : Equiv.Perm (Fin n)} {R : Finset (Fin n)}
    (h213 : Avoids213 π (fun i => i ∉ R)) :
    Avoids213 π.symm (fun y => y ∉ R.image π) := by
  intro a b c hab hbc ha hb hc ⟨hba, hac⟩
  have hnot : ∀ y, y ∉ R.image π → π.symm y ∉ R := fun y hy hmem =>
    hy (Finset.mem_image.mpr ⟨π.symm y, hmem, by simp⟩)
  exact h213 (π.symm b) (π.symm a) (π.symm c) hba hac (hnot b hb) (hnot a ha) (hnot c hc)
    ⟨by simpa using hab, by simpa using hbc⟩

theorem no_red_NE_blue_symm {n : ℕ} {π : Equiv.Perm (Fin n)} {R : Finset (Fin n)}
    (hne : ∀ b r : Fin n, b ∉ R → r ∈ R → b < r → π r < π b) :
    ∀ yb yr : Fin n, yb ∉ R.image π → yr ∈ R.image π → yb < yr → π.symm yr < π.symm yb := by
  intro yb yr hyb hyr hlt
  have hb : π.symm yb ∉ R := fun h => hyb (Finset.mem_image.mpr ⟨π.symm yb, h, by simp⟩)
  have hr : π.symm yr ∈ R := by
    rcases Finset.mem_image.mp hyr with ⟨x, hx, rfl⟩; simpa using hx
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hbr
  · have := congrArg π heq; simp at this; exact ne_of_lt hlt this
  · have := hne (π.symm yb) (π.symm yr) hb hr hbr
    simp at this
    exact lt_asymm hlt this


noncomputable def rankIn {n : ℕ} (s : Finset (Fin n)) (x : Fin n) : ℕ :=
  (s.filter (fun y => y < x)).card

theorem rankIn_lt {n : ℕ} {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    rankIn s x < s.card := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ s)]
  exact ⟨x, hx, by simp⟩

theorem rankIn_strictMono {n : ℕ} {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (_hy : y ∈ s) (hxy : x < y) :
    rankIn s x < rankIn s y := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩

theorem rankIn_lt_iff {n : ℕ} {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (hy : y ∈ s) :
    rankIn s x < rankIn s y ↔ x < y := by
  constructor
  · intro h
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hyx
    · exact lt_irrefl _ h
    · exact lt_asymm h (rankIn_strictMono hy hx hyx)
  · exact rankIn_strictMono hx hy

noncomputable def shiftPermFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) (i : Fin n) : Fin n :=
  let redY : Finset (Fin n) := R.image σ
  let blueY : Finset (Fin n) := (Finset.univ \ R).image σ
  if hi : i ∈ R then
    ⟨rankIn redY (σ i),
     lt_of_lt_of_le (rankIn_lt (Finset.mem_image_of_mem σ hi))
       (by rw [Finset.card_image_of_injective _ σ.injective]; simpa using Finset.card_le_univ R)⟩
  else
    have hbi : i ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hlt : rankIn blueY (σ i) < (Finset.univ \ R).card := by
      simpa [blueY, Finset.card_image_of_injective _ σ.injective] using
        rankIn_lt (Finset.mem_image_of_mem σ hbi)
    have hsum : R.card + (Finset.univ \ R).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ R
      rw [Fintype.card_fin] at this; omega
    ⟨R.card + rankIn blueY (σ i), by omega⟩

theorem shiftPermFun_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) :
    Function.Injective (shiftPermFun σ R) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  unfold shiftPermFun at hv
  have hrcard : (R.image σ).card = R.card := Finset.card_image_of_injective _ σ.injective
  by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hi' := Finset.mem_image_of_mem σ hi
    have hj' := Finset.mem_image_of_mem σ hj
    apply σ.injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hi' hj' hlt) hv
    · exact ne_of_gt (rankIn_strictMono hj' hi' hgt) hv
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hlt := rankIn_lt (Finset.mem_image_of_mem σ hi)
    rw [hrcard] at hlt; omega
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hlt := rankIn_lt (Finset.mem_image_of_mem σ hj)
    rw [hrcard] at hlt; omega
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hbi : i ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hbj : j ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    have hi' := Finset.mem_image_of_mem σ hbi
    have hj' := Finset.mem_image_of_mem σ hbj
    have hreq : rankIn ((Finset.univ \ R).image σ) (σ i) = rankIn ((Finset.univ \ R).image σ) (σ j) := by omega
    apply σ.injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hi' hj' hlt) hreq
    · exact ne_of_gt (rankIn_strictMono hj' hi' hgt) hreq

noncomputable def shiftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (shiftPermFun σ R)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨shiftPermFun_injective σ R, rfl⟩)

theorem shiftPerm_lt_card_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) (i : Fin n) :
    (shiftPerm σ R i).val < R.card ↔ i ∈ R := by
  change (shiftPermFun σ R i).val < R.card ↔ i ∈ R
  unfold shiftPermFun
  by_cases hi : i ∈ R
  · simp only [hi, ↓reduceDIte, iff_true]
    have := rankIn_lt (Finset.mem_image_of_mem σ hi)
    rwa [Finset.card_image_of_injective _ σ.injective] at this
  · simp only [hi, ↓reduceDIte, iff_false]; omega

theorem shiftPerm_lt_iff_of_red {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R) :
    shiftPerm σ R i < shiftPerm σ R j ↔ σ i < σ j := by
  change (shiftPermFun σ R i).val < (shiftPermFun σ R j).val ↔ σ i < σ j
  unfold shiftPermFun
  simp only [hi, hj, ↓reduceDIte]
  exact rankIn_lt_iff (Finset.mem_image_of_mem σ hi) (Finset.mem_image_of_mem σ hj)

theorem shiftPerm_lt_iff_of_blue {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n))
    {i j : Fin n} (hi : i ∉ R) (hj : j ∉ R) :
    shiftPerm σ R i < shiftPerm σ R j ↔ σ i < σ j := by
  change (shiftPermFun σ R i).val < (shiftPermFun σ R j).val ↔ σ i < σ j
  unfold shiftPermFun
  simp only [hi, hj, ↓reduceDIte]
  have hbi : i ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hbj : j ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have hiff := rankIn_lt_iff (Finset.mem_image_of_mem σ hbi) (Finset.mem_image_of_mem σ hbj)
  omega

noncomputable def dominoOfColoring {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Finset (Fin n))
    (h1324 : Avoids1324 π)
    (h132R : Avoids132 π (fun i => i ∈ R))
    (h213B : Avoids213 π (fun i => i ∉ R))
    (hne : ∀ b r : Fin n, b ∉ R → r ∈ R → b < r → π r < π b) : Domino n := by
  let p := shiftPerm π R
  let k : Fin (n + 1) := ⟨R.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ R)⟩
  have hred_iff : ∀ i, (p i).val < k.val ↔ i ∈ R := shiftPerm_lt_card_iff π R
  have hblue_iff : ∀ i, k.val ≤ (p i).val ↔ i ∉ R := fun i => by rw [← hred_iff i]; omega
  have h132 : Avoids132 p (fun i => (p i).val < k.val) := by
    intro a b c hab hbc ha hb hc ⟨hac, hcb⟩
    rw [hred_iff] at ha hb hc
    rw [shiftPerm_lt_iff_of_red π R ha hc] at hac
    rw [shiftPerm_lt_iff_of_red π R hc hb] at hcb
    exact h132R a b c hab hbc ha hb hc ⟨hac, hcb⟩
  have h213 : Avoids213 p (fun i => k.val ≤ (p i).val) := by
    intro a b c hab hbc ha hb hc ⟨hba, hac⟩
    rw [hblue_iff] at ha hb hc
    rw [shiftPerm_lt_iff_of_blue π R hb ha] at hba
    rw [shiftPerm_lt_iff_of_blue π R ha hc] at hac
    exact h213B a b c hab hbc ha hb hc ⟨hba, hac⟩
  have hp1324 : Avoids1324 p := by
    intro i j l m hij hjl hlm ⟨hil, hlj, hjm⟩
    by_cases hjR : j ∈ R
    · have hjlt : (p j).val < k.val := (hred_iff j).mpr hjR
      have hilt : (p i).val < k.val := lt_trans (lt_trans hil hlj) hjlt
      have hllt : (p l).val < k.val := lt_trans hlj hjlt
      exact h132 i j l hij hjl hilt hjlt hllt ⟨hil, hlj⟩
    · by_cases hlR : l ∈ R
      · have hilt : (p i).val < k.val := lt_trans hil ((hred_iff l).mpr hlR)
        have hiR : i ∈ R := (hred_iff i).mp hilt
        have hmge : k.val ≤ (p m).val := le_of_lt (lt_of_le_of_lt ((hblue_iff j).mpr hjR) hjm)
        have hmB : m ∉ R := (hblue_iff m).mp hmge
        have h1 : π i < π l := (shiftPerm_lt_iff_of_red π R hiR hlR).mp hil
        have h2 : π l < π j := hne j l hjR hlR hjl
        have h3 : π j < π m := (shiftPerm_lt_iff_of_blue π R hjR hmB).mp hjm
        exact h1324 i j l m hij hjl hlm ⟨h1, h2, h3⟩
      · have hlge : k.val ≤ (p l).val := (hblue_iff l).mpr hlR
        have hjge : k.val ≤ (p j).val := (hblue_iff j).mpr hjR
        have hmge : k.val ≤ (p m).val := le_of_lt (lt_of_le_of_lt hjge hjm)
        exact h213 j l m hjl hlm hjge hlge hmge ⟨hlj, hjm⟩
  exact ⟨(p, k), hp1324, h132, h213⟩


noncomputable def stdPerm {n c : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = c) : Equiv.Perm (Fin c) := by
  let eX : Fin c ≃o S := S.orderIsoOfFin hcard
  let hcardY : (S.image π).card = c := by
    rw [Finset.card_image_of_injective _ π.injective]; exact hcard
  let eY : Fin c ≃o (S.image π) := (S.image π).orderIsoOfFin hcardY
  refine
    { toFun := fun i => eY.symm ⟨π (eX i).1, Finset.mem_image_of_mem π (eX i).2⟩
      invFun := fun j => eX.symm ⟨π.symm (eY j).1, by
        rcases Finset.mem_image.mp (eY j).2 with ⟨x, hx, hxy⟩
        rw [← hxy]; simpa using hx⟩
      left_inv := fun i => by
        simp only [OrderIso.apply_symm_apply, Equiv.symm_apply_apply, Subtype.coe_eta,
          OrderIso.symm_apply_apply]
      right_inv := fun j => by
        simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply, Subtype.coe_eta,
          OrderIso.symm_apply_apply] }

lemma stdPerm_lt_iff {n c : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = c) (i j : Fin c) :
    stdPerm π S hcard i < stdPerm π S hcard j ↔
      π (S.orderIsoOfFin hcard i).1 < π (S.orderIsoOfFin hcard j).1 := by
  unfold stdPerm
  simp only [Equiv.coe_fn_mk]
  rw [OrderIso.lt_iff_lt]
  rfl

lemma stdPerm_symm {n c : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = c) (hcardY : (S.image π).card = c) :
    (stdPerm π S hcard).symm = stdPerm π.symm (S.image π) hcardY := by
  have himg : (S.image π).image π.symm = S := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
    · intro hx; exact ⟨π x, ⟨x, hx, rfl⟩, by simp⟩
  ext j
  have h1 : ∀ a b : Fin c,
      (stdPerm π S hcard).symm a < (stdPerm π S hcard).symm b ↔
      stdPerm π.symm (S.image π) hcardY a < stdPerm π.symm (S.image π) hcardY b := by
    intro a b
    rw [stdPerm_lt_iff π.symm (S.image π) hcardY a b]
    have hlt : (stdPerm π S hcard).symm a < (stdPerm π S hcard).symm b ↔
        π.symm ((S.image π).orderIsoOfFin hcardY a).1 < π.symm ((S.image π).orderIsoOfFin hcardY b).1 := by
      unfold stdPerm
      simp only [Equiv.coe_fn_symm_mk]
      rw [OrderIso.lt_iff_lt]
      rfl
    exact hlt
  have hcard_lt : ∀ (p : Equiv.Perm (Fin c)) (x : Fin c),
      (Finset.univ.filter (fun y => p y < p x)).card = (p x).val := by
    intro p x
    rw [← Finset.card_range (p x).val]
    apply Finset.card_bij (fun y _ => (p y).val)
    · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ heq; exact p.injective (Fin.ext heq)
    · intro v hv
      have hvc : v < c := lt_trans (Finset.mem_range.mp hv) (p x).isLt
      exact ⟨p.symm ⟨v, hvc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, Finset.mem_range.mp hv]⟩, by simp⟩
  have hc1 := hcard_lt (stdPerm π S hcard).symm j
  have hc2 := hcard_lt (stdPerm π.symm (S.image π) hcardY) j
  have hfeq : Finset.univ.filter (fun y => (stdPerm π S hcard).symm y < (stdPerm π S hcard).symm j) =
      Finset.univ.filter (fun y => stdPerm π.symm (S.image π) hcardY y < stdPerm π.symm (S.image π) hcardY j) := by
    ext y; simp [h1 y j]
  rw [hfeq] at hc1
  omega

lemma stdPerm_eq_of_ord_iff {n c : ℕ} {p q : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hcard : S.card = c)
    (hord : ∀ x ∈ S, ∀ y ∈ S, p x < p y ↔ q x < q y) :
    stdPerm p S hcard = stdPerm q S hcard := by
  ext j
  have h1 : ∀ a b : Fin c,
      stdPerm p S hcard a < stdPerm p S hcard b ↔ stdPerm q S hcard a < stdPerm q S hcard b := by
    intro a b
    rw [stdPerm_lt_iff p S hcard a b, stdPerm_lt_iff q S hcard a b]
    exact hord _ (S.orderIsoOfFin hcard a).2 _ (S.orderIsoOfFin hcard b).2
  have hcard_lt : ∀ (r : Equiv.Perm (Fin c)) (x : Fin c),
      (Finset.univ.filter (fun y => r y < r x)).card = (r x).val := by
    intro r x
    rw [← Finset.card_range (r x).val]
    apply Finset.card_bij (fun y _ => (r y).val)
    · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ heq; exact r.injective (Fin.ext heq)
    · intro v hv
      have hvc : v < c := lt_trans (Finset.mem_range.mp hv) (r x).isLt
      exact ⟨r.symm ⟨v, hvc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, Finset.mem_range.mp hv]⟩, by simp⟩
  have hc1 := hcard_lt (stdPerm p S hcard) j
  have hc2 := hcard_lt (stdPerm q S hcard) j
  have hfeq : Finset.univ.filter (fun y => stdPerm p S hcard y < stdPerm p S hcard j) =
      Finset.univ.filter (fun y => stdPerm q S hcard y < stdPerm q S hcard j) := by
    ext y; simp [h1 y j]
  rw [hfeq] at hc1
  omega

lemma stdPerm_avoids213 {n c : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hcard : S.card = c) (h213 : Avoids213 π (fun x => x ∈ S)) :
    Avoids213 (stdPerm π S hcard) (fun _ => True) := by
  intro i j k hij hjk _ _ _ ⟨hji, hik⟩
  rw [stdPerm_lt_iff] at hji hik
  let eX := S.orderIsoOfFin hcard
  exact h213 (eX i).1 (eX j).1 (eX k).1 (eX.strictMono hij) (eX.strictMono hjk)
    (eX i).2 (eX j).2 (eX k).2 ⟨hji, hik⟩

lemma stdPerm_avoids132 {n c : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hcard : S.card = c) (h132 : Avoids132 π (fun x => x ∈ S)) :
    Avoids132 (stdPerm π S hcard) (fun _ => True) := by
  intro i j k hij hjk _ _ _ ⟨hik, hkj⟩
  rw [stdPerm_lt_iff] at hik hkj
  let eX := S.orderIsoOfFin hcard
  exact h132 (eX i).1 (eX j).1 (eX k).1 (eX.strictMono hij) (eX.strictMono hjk)
    (eX i).2 (eX j).2 (eX k).2 ⟨hik, hkj⟩


def domRedSet {n : ℕ} (D : Domino n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => (D.1.1 x).val < D.1.2.val)

def domBlueSet {n : ℕ} (D : Domino n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => D.1.2.val ≤ (D.1.1 x).val)

lemma domRedSet_card {n : ℕ} (D : Domino n) : (domRedSet D).card = D.1.2.val := by
  trans (Finset.range D.1.2.val).card
  · unfold domRedSet
    apply Finset.card_bij (fun x _ => (D.1.1 x).val)
    · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact D.1.1.injective (Fin.ext h)
    · intro v hv
      have hvn : v < n := lt_of_lt_of_le (Finset.mem_range.mp hv) (Nat.le_of_lt_succ D.1.2.isLt)
      exact ⟨D.1.1.symm ⟨v, hvn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hv]⟩, by simp⟩
  · exact Finset.card_range D.1.2.val

lemma domBlueSet_card {n : ℕ} (D : Domino n) : (domBlueSet D).card = n - D.1.2.val := by
  have hdisj : Disjoint (domRedSet D) (domBlueSet D) := by
    rw [Finset.disjoint_left]; intro x hr hb
    simp only [domRedSet, domBlueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr hb
    omega
  have hunion : domRedSet D ∪ domBlueSet D = Finset.univ := by
    ext x; simp only [domRedSet, domBlueSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsum : (domRedSet D).card + (domBlueSet D).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [domRedSet_card] at hsum; omega

def DominoWithCut (n : ℕ) (m : Fin (n + 1)) : Type :=
  { D : Domino n // D.1.2 = m }

instance instFintypeDominoWithCut (n : ℕ) (m : Fin (n + 1)) : Fintype (DominoWithCut n m) :=
  Subtype.fintype _

instance instDecidableEqDominoWithCut (n : ℕ) (m : Fin (n + 1)) : DecidableEq (DominoWithCut n m) :=
  Subtype.instDecidableEq

noncomputable def domBluePerm {n : ℕ} (D : Domino n) : Av213 (n - D.1.2.val) :=
  ⟨stdPerm D.1.1 (domBlueSet D) (domBlueSet_card D),
   stdPerm_avoids213 (domBlueSet_card D) (fun i j k hij hjk hi hj hk =>
     D.2.2.2 i j k hij hjk (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)⟩

noncomputable def domRedPerm {n : ℕ} (D : Domino n) : Av132 D.1.2.val :=
  ⟨stdPerm D.1.1 (domRedSet D) (domRedSet_card D),
   stdPerm_avoids132 (domRedSet_card D) (fun i j k hij hjk hi hj hk =>
     D.2.2.1 i j k hij hjk (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)⟩

noncomputable def domBluePerm' {n : ℕ} {m : Fin (n + 1)} (D : DominoWithCut n m) : Av213 (n - m.val) :=
  ⟨stdPerm D.1.1.1 (domBlueSet D.1) (by rw [domBlueSet_card, D.2]),
   stdPerm_avoids213 _ (fun i j k hij hjk hi hj hk =>
     D.1.2.2.2 i j k hij hjk (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)⟩

noncomputable def domRedPerm' {n : ℕ} {m : Fin (n + 1)} (D : DominoWithCut n m) : Av132 m.val :=
  ⟨stdPerm D.1.1.1 (domRedSet D.1) (by rw [domRedSet_card, D.2]),
   stdPerm_avoids132 _ (fun i j k hij hjk hi hj hk =>
     D.1.2.2.1 i j k hij hjk (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)⟩

noncomputable def dominoFiber {n : ℕ} (m : Fin (n + 1)) (σ : Av213 (n - m.val)) (τ : Av132 m.val) :
    Finset (DominoWithCut n m) :=
  Finset.univ.filter (fun D => domBluePerm' D = σ ∧ domRedPerm' D = τ)

noncomputable def F_dom {n : ℕ} (m : Fin (n + 1)) (σ : Av213 (n - m.val)) (τ : Av132 m.val) : ℕ :=
  (dominoFiber m σ τ).card

def av213Inv {k : ℕ} (σ : Av213 k) : Av213 k := ⟨σ.1.symm, avoids213_symm σ.2⟩
def av132Inv {m : ℕ} (τ : Av132 m) : Av132 m := ⟨τ.1.symm, avoids132_symm τ.2⟩

lemma perm_eq_of_shiftPerm_and_symm_red {n : ℕ}
    {π₁ π₂ : Equiv.Perm (Fin n)} {R₁ R₂ : Finset (Fin n)}
    (hp : shiftPerm π₁ R₁ = shiftPerm π₂ R₂)
    (hk : R₁.card = R₂.card)
    (himg : R₁.image π₁ = R₂.image π₂) : π₁ = π₂ := by
  have hR : R₁ = R₂ := by
    ext i; rw [← shiftPerm_lt_card_iff π₁, ← shiftPerm_lt_card_iff π₂, hp, hk]
  have hBlueY : (Finset.univ \ R₁).image π₁ = (Finset.univ \ R₂).image π₂ := by
    ext y
    have hiff : ∀ (π : Equiv.Perm (Fin n)) (R : Finset (Fin n)),
        y ∈ (Finset.univ \ R).image π ↔ y ∉ R.image π := by
      intro π R; constructor
      · rintro hy hr
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hr with ⟨x', hx', hxx'⟩
        have := π.injective hxx'; subst this
        exact (Finset.mem_sdiff.mp hx).2 hx'
      · intro hnot
        refine Finset.mem_image.mpr ⟨π.symm y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr => ?_⟩, by simp⟩
        exact hnot (Finset.mem_image.mpr ⟨π.symm y, hr, by simp⟩)
    rw [hiff π₁ R₁, hiff π₂ R₂, himg]
  ext x
  have hpx : (shiftPermFun π₁ R₁ x).val = (shiftPermFun π₂ R₂ x).val :=
    congrArg (fun q => (q x).val) hp
  unfold shiftPermFun at hpx
  by_cases hx : x ∈ R₁
  · have hx2 : x ∈ R₂ := hR ▸ hx
    simp only [hx, hx2, ↓reduceDIte] at hpx
    rw [himg] at hpx
    have hm1 : π₁ x ∈ R₂.image π₂ := himg ▸ Finset.mem_image_of_mem π₁ hx
    have hm2 : π₂ x ∈ R₂.image π₂ := Finset.mem_image_of_mem π₂ hx2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h => hne (congrArg Fin.val h))) with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hm1 hm2 (Fin.lt_def.mpr hlt)) hpx
    · exact ne_of_gt (rankIn_strictMono hm2 hm1 (Fin.lt_def.mpr hgt)) hpx
  · have hx2 : x ∉ R₂ := hR ▸ hx
    simp only [hx, hx2, ↓reduceDIte] at hpx
    rw [hk, hBlueY] at hpx
    have hreq : rankIn ((Finset.univ \ R₂).image π₂) (π₁ x) =
        rankIn ((Finset.univ \ R₂).image π₂) (π₂ x) := by omega
    have hm1 : π₁ x ∈ (Finset.univ \ R₂).image π₂ :=
      hBlueY ▸ Finset.mem_image_of_mem π₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hm2 : π₂ x ∈ (Finset.univ \ R₂).image π₂ :=
      Finset.mem_image_of_mem π₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx2⟩)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h => hne (congrArg Fin.val h))) with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hm1 hm2 (Fin.lt_def.mpr hlt)) hreq
    · exact ne_of_gt (rankIn_strictMono hm2 hm1 (Fin.lt_def.mpr hgt)) hreq

theorem card_av1324_le_sum_F_mul_F_inv (n : ℕ) :
    Fintype.card (Av1324 n) ≤
      ∑ m : Fin (n + 1), ∑ σ : Av213 (n - m.val), ∑ τ : Av132 m.val,
        F_dom m σ τ * F_dom m (av213Inv σ) (av132Inv τ) := by
  let Target := Σ (m : Fin (n + 1)) (σ : Av213 (n - m.val)) (τ : Av132 m.val),
    { D : DominoWithCut n m // D ∈ dominoFiber m σ τ } ×
    { D : DominoWithCut n m // D ∈ dominoFiber m (av213Inv σ) (av132Inv τ) }
  have hcard_target : Fintype.card Target =
      ∑ m : Fin (n + 1), ∑ σ : Av213 (n - m.val), ∑ τ : Av132 m.val,
        F_dom m σ τ * F_dom m (av213Inv σ) (av132Inv τ) := by
    simp only [Target, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, F_dom]
  rw [← hcard_target]
  let toTarget : Av1324 n → Target := fun ⟨π, h1324⟩ =>
    let R := greedyRed π
    let m : Fin (n + 1) := ⟨R.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ R)⟩
    let D₁_raw : Domino n := dominoOfColoring π R h1324
      (greedyRed_avoids132 π) (greedyBlue_avoids213 h1324)
      (fun b r hb hr hbr => no_red_NE_blue h1324 hb hr hbr)
    let D₁ : DominoWithCut n m := ⟨D₁_raw, rfl⟩
    let R' := R.image π
    have hR'_card : R'.card = R.card := Finset.card_image_of_injective _ π.injective
    let D₂_raw : Domino n := dominoOfColoring π.symm R' (avoids1324_symm h1324)
      (avoids132_image_symm (greedyRed_avoids132 π))
      (avoids213_image_symm (greedyBlue_avoids213 h1324))
      (no_red_NE_blue_symm (fun b r hb hr hbr => no_red_NE_blue h1324 hb hr hbr))
    let D₂ : DominoWithCut n m := ⟨D₂_raw, Fin.ext hR'_card⟩
    let σ := domBluePerm' D₁
    let τ := domRedPerm' D₁
    have hD₁_mem : D₁ ∈ dominoFiber m σ τ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
    have hD₁_red : domRedSet D₁.1 = R := by
      ext x; simp only [domRedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact shiftPerm_lt_card_iff π R x
    have hD₁_blue : domBlueSet D₁.1 = Finset.univ \ R := by
      ext x; simp only [domBlueSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [← shiftPerm_lt_card_iff π R x]; change R.card ≤ (shiftPerm π R x).val ↔ ¬ (shiftPerm π R x).val < R.card; omega
    have hD₂_red : domRedSet D₂.1 = R' := by
      ext y; simp only [domRedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact shiftPerm_lt_card_iff π.symm R' y
    have hD₂_blue : domBlueSet D₂.1 = (Finset.univ \ R).image π := by
      ext y
      simp only [domBlueSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff : R'.card ≤ (shiftPerm π.symm R' y).val ↔ y ∉ R' := by
        rw [← shiftPerm_lt_card_iff π.symm R' y]; omega
      change R'.card ≤ (shiftPerm π.symm R' y).val ↔ y ∈ (Finset.univ \ R).image π
      rw [hiff]
      constructor
      · intro hnot
        refine Finset.mem_image.mpr ⟨π.symm y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr => ?_⟩, by simp⟩
        exact hnot (Finset.mem_image.mpr ⟨π.symm y, hr, by simp⟩)
      · intro hy hr
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hr with ⟨x', hx', hxx'⟩
        have := π.injective hxx'; subst this
        exact (Finset.mem_sdiff.mp hx).2 hx'
    have hτ_eq : τ.1 = stdPerm π R rfl := by
      have hc : (domRedSet D₁.1).card = m.val := by rw [domRedSet_card, D₁.2]
      have h1 : τ.1 = stdPerm D₁.1.1.1 (domRedSet D₁.1) hc := rfl
      rw [h1]
      have h2 := stdPerm_eq_of_ord_iff (p := D₁.1.1.1) (q := π) hc (fun x hx y hy => by
        rw [hD₁_red] at hx hy; exact shiftPerm_lt_iff_of_red π R hx hy)
      rw [h2]; congr 1
    have hD₂_red_eq : (domRedPerm' D₂).1 = (av132Inv τ).1 := by
      change (domRedPerm' D₂).1 = τ.1.symm
      rw [hτ_eq, stdPerm_symm π R rfl hR'_card]
      have hc2 : (domRedSet D₂.1).card = m.val := by rw [domRedSet_card, D₂.2]
      have h1 : (domRedPerm' D₂).1 = stdPerm D₂.1.1.1 (domRedSet D₂.1) hc2 := rfl
      rw [h1]
      have h2 := stdPerm_eq_of_ord_iff (p := D₂.1.1.1) (q := π.symm) hc2 (fun x hx y hy => by
        rw [hD₂_red] at hx hy; exact shiftPerm_lt_iff_of_red π.symm R' hx hy)
      rw [h2]; congr 1
    have hB_card : (Finset.univ \ R).card = n - m.val := by
      rw [← hD₁_blue, domBlueSet_card, D₁.2]
    have hB'_card : ((Finset.univ \ R).image π).card = n - m.val := by
      rw [Finset.card_image_of_injective _ π.injective]; exact hB_card
    have hσ_eq : σ.1 = stdPerm π (Finset.univ \ R) hB_card := by
      have hc : (domBlueSet D₁.1).card = n - m.val := by rw [domBlueSet_card, D₁.2]
      have h1 : σ.1 = stdPerm D₁.1.1.1 (domBlueSet D₁.1) hc := rfl
      rw [h1]
      have h2 := stdPerm_eq_of_ord_iff (p := D₁.1.1.1) (q := π) hc (fun x hx y hy => by
        rw [hD₁_blue] at hx hy
        exact shiftPerm_lt_iff_of_blue π R (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2)
      rw [h2]; congr 1
    have hD₂_blue_eq : (domBluePerm' D₂).1 = (av213Inv σ).1 := by
      change (domBluePerm' D₂).1 = σ.1.symm
      rw [hσ_eq, stdPerm_symm π (Finset.univ \ R) hB_card hB'_card]
      have hc2 : (domBlueSet D₂.1).card = n - m.val := by rw [domBlueSet_card, D₂.2]
      have h1 : (domBluePerm' D₂).1 = stdPerm D₂.1.1.1 (domBlueSet D₂.1) hc2 := rfl
      rw [h1]
      have h2 := stdPerm_eq_of_ord_iff (p := D₂.1.1.1) (q := π.symm) hc2 (fun x hx y hy => by
        rw [hD₂_blue] at hx hy
        have hx' : x ∉ R' := by
          intro hr
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hr with ⟨b, hb, hab⟩
          have := π.injective hab; subst this; exact (Finset.mem_sdiff.mp ha).2 hb
        have hy' : y ∉ R' := by
          intro hr
          rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hr with ⟨b, hb, hab⟩
          have := π.injective hab; subst this; exact (Finset.mem_sdiff.mp ha).2 hb
        exact shiftPerm_lt_iff_of_blue π.symm R' hx' hy')
      rw [h2]; congr 1
    have hD₂_mem : D₂ ∈ dominoFiber m (av213Inv σ) (av132Inv τ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hD₂_blue_eq, Subtype.ext hD₂_red_eq⟩
    ⟨m, σ, τ, (⟨D₁, hD₁_mem⟩, ⟨D₂, hD₂_mem⟩)⟩
  apply Fintype.card_le_of_injective toTarget
  intro s₁ s₂ heq
  have hm : (greedyRed s₁.1).card = (greedyRed s₂.1).card := by
    have h := congrArg (fun x : Target => x.1.val) heq
    exact h
  have hD₁_perm : shiftPerm s₁.1 (greedyRed s₁.1) = shiftPerm s₂.1 (greedyRed s₂.1) := by
    have h := congrArg (fun x : Target => x.2.2.2.1.1.1.1.1) heq
    exact h
  have hD₂_perm : shiftPerm s₁.1.symm ((greedyRed s₁.1).image s₁.1) =
      shiftPerm s₂.1.symm ((greedyRed s₂.1).image s₂.1) := by
    have h := congrArg (fun x : Target => x.2.2.2.2.1.1.1.1) heq
    exact h
  have hR'_card : ((greedyRed s₁.1).image s₁.1).card = ((greedyRed s₂.1).image s₂.1).card := by
    rw [Finset.card_image_of_injective _ s₁.1.injective, Finset.card_image_of_injective _ s₂.1.injective]
    exact hm
  have himg : (greedyRed s₁.1).image s₁.1 = (greedyRed s₂.1).image s₂.1 := by
    ext y
    rw [← shiftPerm_lt_card_iff s₁.1.symm, ← shiftPerm_lt_card_iff s₂.1.symm, hD₂_perm, hR'_card]
  exact Subtype.ext (perm_eq_of_shiftPerm_and_symm_red hD₁_perm hm himg)

def domColorX {n : ℕ} (D : Domino n) (x : Fin n) : Bool :=
  decide (D.1.2.val ≤ (D.1.1 x).val)

lemma domino_eq_of_fiber_colorX {n : ℕ} {m : Fin (n + 1)}
    {σ : Av213 (n - m.val)} {τ : Av132 m.val}
    {D₁ D₂ : DominoWithCut n m}
    (h1 : D₁ ∈ dominoFiber m σ τ) (h2 : D₂ ∈ dominoFiber m σ τ)
    (hc : domColorX D₁.1 = domColorX D₂.1) : D₁ = D₂ := by
  have hBset : domBlueSet D₁.1 = domBlueSet D₂.1 := by
    ext x
    have hcx := congrFun hc x
    simp only [domBlueSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [domColorX, decide_eq_decide] at hcx
    exact hcx
  have hRset : domRedSet D₁.1 = domRedSet D₂.1 := by
    ext x
    have hcx := congrFun hc x
    simp only [domRedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [domColorX, decide_eq_decide] at hcx
    omega
  have hBperm : (domBluePerm' D₁).1 = (domBluePerm' D₂).1 := by
    have ha := (Finset.mem_filter.mp h1).2.1
    have hb := (Finset.mem_filter.mp h2).2.1
    rw [ha, hb]
  have hRperm : (domRedPerm' D₁).1 = (domRedPerm' D₂).1 := by
    have ha := (Finset.mem_filter.mp h1).2.2
    have hb := (Finset.mem_filter.mp h2).2.2
    rw [ha, hb]
  have hord : ∀ x y : Fin n, D₁.1.1.1 x < D₁.1.1.1 y ↔ D₂.1.1.1 x < D₂.1.1.1 y := by
    intro x y
    have hcx : (D₁.1.1.1 x).val < m.val ↔ (D₂.1.1.1 x).val < m.val := by
      have := Finset.ext_iff.mp hRset x
      simpa [domRedSet, D₁.2, D₂.2] using this
    have hcy : (D₁.1.1.1 y).val < m.val ↔ (D₂.1.1.1 y).val < m.val := by
      have := Finset.ext_iff.mp hRset y
      simpa [domRedSet, D₁.2, D₂.2] using this
    by_cases hx : (D₁.1.1.1 x).val < m.val <;> by_cases hy : (D₁.1.1.1 y).val < m.val
    ·
      have hx1 : x ∈ domRedSet D₁.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [D₁.2]; exact hx⟩
      have hy1 : y ∈ domRedSet D₁.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [D₁.2]; exact hy⟩
      have hc1 : (domRedSet D₁.1).card = m.val := by rw [domRedSet_card, D₁.2]
      let e1 := (domRedSet D₁.1).orderIsoOfFin hc1
      let ix := e1.symm ⟨x, hx1⟩
      let iy := e1.symm ⟨y, hy1⟩
      have h1lt : stdPerm D₁.1.1.1 (domRedSet D₁.1) hc1 ix < stdPerm D₁.1.1.1 (domRedSet D₁.1) hc1 iy ↔
          D₁.1.1.1 x < D₁.1.1.1 y := by
        rw [stdPerm_lt_iff]; simp [ix, iy, e1]
      have h2lt : stdPerm D₂.1.1.1 (domRedSet D₁.1) hc1 ix < stdPerm D₂.1.1.1 (domRedSet D₁.1) hc1 iy ↔
          D₂.1.1.1 x < D₂.1.1.1 y := by
        rw [stdPerm_lt_iff]; simp [ix, iy, e1]
      have heq_std : stdPerm D₁.1.1.1 (domRedSet D₁.1) hc1 = stdPerm D₂.1.1.1 (domRedSet D₁.1) hc1 := by
        have h' : stdPerm D₁.1.1.1 (domRedSet D₁.1) hc1 =
            stdPerm D₂.1.1.1 (domRedSet D₂.1) (by rw [domRedSet_card, D₂.2]) := hRperm
        rw [h']; congr 1; exact hRset.symm
      rw [← h1lt, heq_std, h2lt]
    ·
      have hx2 := hcx.mp hx
      have hy2 : ¬ (D₂.1.1.1 y).val < m.val := mt hcy.mpr hy
      constructor <;> intro _ <;> exact Fin.lt_def.mpr (by omega)
    ·
      have hx2 : ¬ (D₂.1.1.1 x).val < m.val := mt hcx.mpr hx
      have hy2 := hcy.mp hy
      constructor <;> intro h <;> (have := Fin.lt_def.mp h; omega)
    ·
      have hx1 : x ∈ domBlueSet D₁.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [D₁.2]; omega⟩
      have hy1 : y ∈ domBlueSet D₁.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [D₁.2]; omega⟩
      have hc1 : (domBlueSet D₁.1).card = n - m.val := by rw [domBlueSet_card, D₁.2]
      let e1 := (domBlueSet D₁.1).orderIsoOfFin hc1
      let ix := e1.symm ⟨x, hx1⟩
      let iy := e1.symm ⟨y, hy1⟩
      have h1lt : stdPerm D₁.1.1.1 (domBlueSet D₁.1) hc1 ix < stdPerm D₁.1.1.1 (domBlueSet D₁.1) hc1 iy ↔
          D₁.1.1.1 x < D₁.1.1.1 y := by
        rw [stdPerm_lt_iff]; simp [ix, iy, e1]
      have h2lt : stdPerm D₂.1.1.1 (domBlueSet D₁.1) hc1 ix < stdPerm D₂.1.1.1 (domBlueSet D₁.1) hc1 iy ↔
          D₂.1.1.1 x < D₂.1.1.1 y := by
        rw [stdPerm_lt_iff]; simp [ix, iy, e1]
      have heq_std : stdPerm D₁.1.1.1 (domBlueSet D₁.1) hc1 = stdPerm D₂.1.1.1 (domBlueSet D₁.1) hc1 := by
        have h' : stdPerm D₁.1.1.1 (domBlueSet D₁.1) hc1 =
            stdPerm D₂.1.1.1 (domBlueSet D₂.1) (by rw [domBlueSet_card, D₂.2]) := hBperm
        rw [h']; congr 1; exact hBset.symm
      rw [← h1lt, heq_std, h2lt]
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · ext x
    have hcard_lt : ∀ (p : Equiv.Perm (Fin n)) (z : Fin n),
        (Finset.univ.filter (fun y => p y < p z)).card = (p z).val := by
      intro p z
      rw [← Finset.card_range (p z).val]
      apply Finset.card_bij (fun y _ => (p y).val)
      · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
      · intro y₁ _ y₂ _ heq; exact p.injective (Fin.ext heq)
      · intro v hv
        have hvn : v < n := lt_trans (Finset.mem_range.mp hv) (p z).isLt
        exact ⟨p.symm ⟨v, hvn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, Finset.mem_range.mp hv]⟩, by simp⟩
    have hc1 := hcard_lt D₁.1.1.1 x
    have hc2 := hcard_lt D₂.1.1.1 x
    have hfeq : Finset.univ.filter (fun y => D₁.1.1.1 y < D₁.1.1.1 x) =
        Finset.univ.filter (fun y => D₂.1.1.1 y < D₂.1.1.1 x) := by
      ext y; simp [hord y x]
    rw [hfeq] at hc1; omega
  · rw [D₁.2, D₂.2]

end Av1324C30aUB
