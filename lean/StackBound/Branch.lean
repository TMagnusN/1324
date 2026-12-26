module

public import StackBound.Double

@[expose] public section

open Finset
namespace StackBound
noncomputable section

def pick {α : Type} (b : Bool) (w : α × α) := if b then w.1 else w.2
def put {α : Type} (b : Bool) (a : α) (w : α × α) :=
  if b then (a,w.2) else (w.1,a)
def head (b : Bool) (w : Cell) := (pick b w).headD 0
def tail (b : Bool) (w : Cell) := put b (pick b w).tail w
def state (M : Machine) (w : Cell) : Group := (M.code true w.1,M.code false w.2)
def letter (d : ℕ) := (3/2:ℝ) * (2/3:ℝ)^d

lemma letter_pos (d : ℕ) : 0 < letter d := by unfold letter; positivity

lemma decompose {w : Cell} {b : Bool} (h : pick b w ≠ []) :
    put b (head b w :: pick b (tail b w)) (tail b w) = w ∧
    len w = len (tail b w) + 1 ∧ load w = load (tail b w) + head b w ∧
    wt w = letter (head b w) * wt (tail b w) := by
  obtain ⟨u,v⟩ := w
  cases b
  · cases v with
    | nil => exact False.elim (h rfl)
    | cons d ds =>
      simp only [pick,put,head,tail,len,load,wt,letter,Bool.false_eq_true,ite_false,
        List.headD_cons,List.tail_cons,List.sum_cons,List.length_cons]
      refine ⟨trivial,by omega,by omega,?_⟩
      rw [show u.sum + (d + ds.sum) = (u.sum + ds.sum) + d by omega,
        ← Nat.add_assoc, pow_add (2/3:ℝ) _ d, pow_succ]
      ring
  · cases u with
    | nil => exact False.elim (h rfl)
    | cons d ds =>
      simp only [pick,put,head,tail,len,load,wt,letter,ite_true,
        List.headD_cons,List.tail_cons,List.sum_cons,List.length_cons]
      refine ⟨trivial,by omega,by omega,?_⟩
      rw [Nat.add_assoc d,
        show ds.length + 1 + v.length = ds.length + v.length + 1 by omega,
        pow_add (2/3:ℝ) d,pow_succ]
      ring

lemma code_step {M : Machine} {b : Bool} {w : Cell} {i : Group} (hw : state M w = i)
    (h : pick b w ≠ []) :
    state M (tail b w) = put b (pick b (state M (tail b w))) i ∧
    M.cons b (head b w) (pick b (state M (tail b w))) = pick b i := by
  subst i
  obtain ⟨u,v⟩ := w
  cases b
  · cases v with
    | nil => exact False.elim (h rfl)
    | cons => exact ⟨rfl,rfl⟩
  · cases u with
    | nil => exact False.elim (h rfl)
    | cons => exact ⟨rfl,rfl⟩

def branch (M : Machine) (l s : ℕ) (b : Bool) (w : Cell) : ℕ :=
  if pick b w = [] then 0
  else if M.step b s (head b w) < M.states then
    (M.paths l (M.step b s (head b w)) (tail b w).1 (tail b w).2).card
  else 0

def expense (M : Machine) (l s : ℕ) (b : Bool) (w : Cell) :=
  wt w * (branch M l s b w : ℝ)^2

lemma expense_nonneg (M : Machine) (l s : ℕ) (b : Bool) (w : Cell) :
    0 ≤ expense M l s b w := mul_nonneg (wt_pos _).le (sq_nonneg _)

lemma path_le (M : Machine) (l s : ℕ) (w : Cell) :
    (M.paths (l+1) s w.1 w.2).card ≤ branch M l s true w + branch M l s false w := by
  rw [Machine.paths]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · obtain ⟨u,v⟩ := w
    cases u with
    | nil => simp [Machine.nextSet,branch,pick]
    | cons d ds =>
      by_cases h : M.step true s d < M.states
      · simpa [branch,pick,put,head,tail,Machine.nextSet,h] using
          (card_image_le (s := M.paths l (M.step true s d) ds v) (f := List.cons true))
      · simp [Machine.nextSet,h]
  · obtain ⟨u,v⟩ := w
    cases v with
    | nil => simp [Machine.nextSet,branch,pick]
    | cons d ds =>
      by_cases h : M.step false s d < M.states
      · simpa [branch,pick,put,head,tail,Machine.nextSet,h] using
          (card_image_le (s := M.paths l (M.step false s d) u ds) (f := List.cons false))
      · simp [Machine.nextSet,h]

lemma expense_cons {M : Machine} {l s : ℕ} {b : Bool} {w : Cell} (h : pick b w ≠ []) :
    expense M l s b w = if M.step b s (head b w) < M.states then
      letter (head b w) * cost M l (M.step b s (head b w)) (tail b w) else 0 := by
  simp only [expense,branch,ite_eq_right h,(decompose h).2.2.2,cost]
  split <;> simp [mul_assoc]

theorem combine {ι : Type} (M : Machine) (l s : ℕ) (I : Finset ι) (f : ι → Cell)
    {A B W : ℝ}
    (hA : ∑ i ∈ I, expense M l s true (f i) ≤ A)
    (hB : ∑ i ∈ I, expense M l s false (f i) ≤ B)
    (hgap : A+B ≤ W) (hsq : 4*A*B ≤ (W-(A+B))^2) :
    ∑ i ∈ I, cost M (l+1) s (f i) ≤ W := by
  let t := fun i => wt (f i) * branch M l s true (f i) * branch M l s false (f i)
  have a i (_ : i ∈ I) := expense_nonneg M l s true (f i)
  have b i (_ : i ∈ I) := expense_nonneg M l s false (f i)
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul I (r := t) a b (fun i _ => by
    dsimp [t,expense]; exact le_of_eq (by ring))
  have both := hh.trans (mul_le_mul hA hB (sum_nonneg b) ((sum_nonneg a).trans hA))
  have cross : 2 * (∑ i ∈ I, t i) ≤ W-(A+B) := by
    by_contra! bad
    have ht := sub_nonneg.mpr hgap
    nlinarith [sq_lt_sq' (by linarith : -(2 * ∑ i ∈ I, t i) < W-(A+B)) bad]
  have est : ∑ i ∈ I, cost M (l+1) s (f i) ≤
      ∑ i ∈ I, (expense M l s true (f i) + expense M l s false (f i) + 2 * t i) := by
    apply sum_le_sum
    intro i _
    have hi : ((M.paths (l+1) s (f i).1 (f i).2).card : ℝ) ≤
        (branch M l s true (f i) : ℝ) + branch M l s false (f i) := by
      exact_mod_cast path_le M l s (f i)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2)
      (wt_pos (f i)).le).trans ?_
    dsimp [expense,t]
    exact le_of_eq (by ring)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at est
  linarith

end
end StackBound
