module

public import C30aV2.Defs
public import Mathlib.Analysis.Subadditive
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace StackBound
open Av1324C30aUB Filter
open scoped Topology
noncomputable section

variable {m n : ℕ}

def skew (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m+n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr a b).trans
    ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))))

lemma skew_left (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (i : Fin m) :
    (skew a b (Fin.castAdd n i)).val = n + (a i).val := by
  simp [skew, Nat.add_comm]
lemma skew_right (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (j : Fin n) :
    (skew a b (Fin.natAdd m j)).val = (b j).val := by
  simp [skew]

lemma dichotomy (x : Fin (m+n)) :
    (∃ i : Fin m, Fin.castAdd n i = x) ∨ (∃ j : Fin n, Fin.natAdd m j = x) := by
  obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective x
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

lemma skew_avoids (a : Av1324 m) (b : Av1324 n) : Avoids1324 (skew a.1 b.1) := by
  intro i j k l ij jk kl
  rintro ⟨ik,kj,jl⟩
  rcases dichotomy i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases dichotomy j with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    rcases dichotomy k with ⟨k,rfl⟩|⟨k,rfl⟩ <;>
    rcases dichotomy l with ⟨l,rfl⟩|⟨l,rfl⟩ <;>
    simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd,skew_left,skew_right] at * <;>
    try omega
  · exact a.2 i j k l ij jk kl ⟨by omega,by omega,by omega⟩
  · exact b.2 i j k l (by omega) (by omega) (by omega) ⟨ik,kj,jl⟩

theorem supermul (m n : ℕ) :
    Fintype.card (Av1324 m) * Fintype.card (Av1324 n) ≤ Fintype.card (Av1324 (m+n)) := by
  rw [← Fintype.card_prod]
  let f (p : Av1324 m × Av1324 n) : Av1324 (m+n) :=
    ⟨skew p.1.1 p.2.1,skew_avoids p.1 p.2⟩
  refine Fintype.card_le_of_injective f ?_
  intro p q he
  have e : skew p.1.1 p.2.1 = skew q.1.1 q.2.1 := congrArg Subtype.val he
  apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.Perm.ext <;> intro i <;> apply Fin.ext
  · exact Nat.add_left_cancel ((skew_left _ _ i).symm.trans
      ((congrArg (fun σ : Equiv.Perm (Fin (m+n)) => (σ (Fin.castAdd n i)).val) e).trans
        (skew_left _ _ i)))
  · exact (skew_right _ _ i).symm.trans
      ((congrArg (fun σ : Equiv.Perm (Fin (m+n)) => (σ (Fin.natAdd m i)).val) e).trans
        (skew_right _ _ i))

def S (n : ℕ) : ℝ := Fintype.card (Av1324 n)

lemma S_pos (n : ℕ) : 0 < S n := by
  have h : Avoids1324 (Fin.revPerm : Equiv.Perm (Fin n)) := by
    intro i j k l ij jk kl
    rintro ⟨ik,_,_⟩
    simp at ik
    omega
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (Av1324 n) from ⟨⟨_,h⟩⟩)
  exact Nat.cast_pos.mpr hp

theorem inv_submul : Submultiplicative (fun n => (S n)⁻¹) := by
  intro m n
  dsimp
  rw [← mul_inv]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (mul_pos (S_pos _) (S_pos _))
  unfold S
  exact_mod_cast supermul m n


def roots (n : ℕ) := S n ^ (n : ℝ)⁻¹

def C30 : ℝ := inv_submul.lim⁻¹

lemma roots_pos (n : ℕ) : 0 < roots n := Real.rpow_pos_of_pos (S_pos _) _

lemma inv_tendsto : Tendsto (fun n => (roots n)⁻¹) atTop (𝓝 inv_submul.lim) := by
  have h := inv_submul.tendsto_lim (fun n => inv_nonneg.mpr (S_pos n).le)
  simpa only [Real.inv_rpow (S_pos _).le,roots] using h

lemma inv_lower {B : ℝ} (hb : 0 < B) (hB : TargetBound B) : B⁻¹ ≤ inv_submul.lim := by
  obtain ⟨A,ha,h⟩ := hB
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have t' : Tendsto (fun n : ℕ => A ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
    ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero A)).comp t
  have t'' := (t'.mul_const B).inv₀ (by positivity)
  rw [one_mul] at t''
  apply le_of_tendsto_of_tendsto t'' inv_tendsto
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← one_div,← one_div (roots n)]
  apply one_div_le_one_div_of_le (roots_pos _)
  have e := Real.rpow_le_rpow (S_pos n).le (h n) (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  rw [Real.mul_rpow ha.le (pow_nonneg hb.le _), Real.pow_rpow_inv_natCast hb.le hn] at e
  exact e

theorem limit_bound {B : ℝ} (hb : 0 < B) (hB : TargetBound B) :
    Tendsto roots atTop (𝓝 C30) ∧ 0 < C30 ∧ C30 ≤ B ∧ ∀ n : ℕ, S n ≤ C30^n := by
  have hi := inv_lower hb hB
  have hp : 0 < inv_submul.lim := (inv_pos.mpr hb).trans_le hi
  have hc : 0 < C30 := inv_pos.mpr hp
  refine ⟨?_,hc,?_,?_⟩
  · simpa only [inv_inv,C30] using inv_tendsto.inv₀ hp.ne'
  · have e := one_div_le_one_div_of_le (inv_pos.mpr hb) hi
    simpa only [one_div,inv_inv,C30] using e
  intro n
  by_cases hn : n = 0
  · subst n
    rw [pow_zero,S]
    have h := Fintype.card_le_of_injective (fun σ : Av1324 0 => σ.val) Subtype.val_injective
    simpa using (Nat.cast_le (α := ℝ)).mpr h
  have e := inv_submul.lim_le_rpow (fun k => inv_nonneg.mpr (S_pos k).le) hn
  rw [Real.inv_rpow (S_pos n).le] at e
  have g : roots n ≤ C30 := by
    simpa only [one_div,inv_inv,C30,roots] using one_div_le_one_div_of_le hp e
  have f := pow_le_pow_left₀ (roots_pos _).le g n
  rw [roots,← Real.rpow_natCast,← Real.rpow_mul (S_pos n).le,
    inv_mul_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0),Real.rpow_one] at f
  exact f

end
end StackBound

