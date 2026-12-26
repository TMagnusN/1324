module

public import StackBound.Safety
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

open Av1324C30aUB Finset
namespace StackBound
noncomputable section

abbrev Cell := List ℕ × List ℕ
abbrev Group := ℕ × ℕ
abbrev Cells (n : ℕ) := Σ t : Fin (n+1), Av213 (n-t.val) × Av132 t.val

def encode {n : ℕ} (z : Cells n) : Cell := (blueCode z.2.1,redCode z.2.2)
def fibre {n : ℕ} (z : Cells n) : ℕ := F_dom z.1 z.2.1 z.2.2

lemma encode_injective (n : ℕ) : Function.Injective (@encode n) := by
  rintro ⟨t,p,q⟩ ⟨t',p',q'⟩ h
  have e : (blueCode p,redCode q) = (blueCode p',redCode q') := h
  have lt : t = t' := by
    apply Fin.ext
    simpa using congrArg (fun z : Cell => z.2.length) e
  subst t'
  obtain ⟨hp,hq⟩ := Prod.mk.inj e
  rw [blueCode_inj hp,redCode_inj hq]

def invert (n : ℕ) : Cells n ≃ Cells n where
  toFun z := ⟨z.1,av213Inv z.2.1,av132Inv z.2.2⟩
  invFun z := ⟨z.1,av213Inv z.2.1,av132Inv z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cauchy_domino (n : ℕ) :
    (Fintype.card (Av1324 n) : ℝ) ≤ ∑ z : Cells n, (fibre z : ℝ)^2 := by
  have h : Fintype.card (Av1324 n) ≤ ∑ z : Cells n, fibre z * fibre (invert n z) := by
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    exact card_av1324_le_sum_F_mul_F_inv n
  have h' : (Fintype.card (Av1324 n) : ℝ) ≤
      ∑ z : Cells n, (fibre z : ℝ) * fibre (invert n z) := by exact_mod_cast h
  refine h'.trans ?_
  have hh : ∑ z : Cells n, 2 * ((fibre z : ℝ) * fibre (invert n z)) ≤
      ∑ z : Cells n, ((fibre z : ℝ)^2 + (fibre (invert n z) : ℝ)^2) := by
    apply sum_le_sum
    intro z _
    nlinarith [sq_nonneg ((fibre z : ℝ) - fibre (invert n z))]
  rw [← mul_sum,sum_add_distrib,(invert n).sum_comp (fun z => (fibre z : ℝ)^2)] at hh
  linarith

def load (w : Cell) := w.1.sum + w.2.sum
def len (w : Cell) := w.1.length + w.2.length
def wt (w : Cell) : ℝ := (3/2:ℝ)^len w * (2/3:ℝ)^load w
def cost (M : Machine) (l s : ℕ) (w : Cell) : ℝ :=
  wt w * ((M.paths l s w.1 w.2).card : ℝ)^2

lemma wt_pos (w : Cell) : 0 < wt w := by unfold wt; positivity

lemma cost_nonneg (M : Machine) (l s : ℕ) (w : Cell) : 0 ≤ cost M l s w :=
  mul_nonneg (wt_pos w).le (sq_nonneg _)

lemma encoded_len {n : ℕ} (z : Cells n) : len (encode z) = n := by
  simp only [len,encode,len_blue,len_red]
  have := z.1.isLt
  omega

lemma encoded_load {n : ℕ} (z : Cells n) : load (encode z) ≤ n := by
  have := z.1.isLt
  exact le_trans (Nat.add_le_add (blue_mass z.2.1) (red_mass z.2.2)) (by omega)

lemma encoded_wt {n : ℕ} (z : Cells n) : 1 ≤ wt (encode z) := by
  rw [wt,encoded_len]
  have h : (2/3:ℝ)^n ≤ (2/3:ℝ)^load (encode z) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (encoded_load z)
  calc
    1 = (3/2:ℝ)^n * (2/3:ℝ)^n := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem count_le_cost {M : Machine} (hm : M.valid) (n : ℕ) :
    (Fintype.card (Av1324 n) : ℝ) ≤ ∑ z : Cells n, cost M n 0 (encode z) := by
  refine (cauchy_domino n).trans (sum_le_sum (fun z _ => ?_))
  have h : (fibre z : ℝ) ≤ ((M.paths n 0 (encode z).1 (encode z).2).card : ℝ) :=
    Nat.cast_le.mpr (F_bound hm z.1 z.2.1 z.2.2)
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  exact h2.trans (le_mul_of_one_le_left (sq_nonneg _) (encoded_wt z))

end
end StackBound
