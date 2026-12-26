module

public import Av1324C30aLB.TripleSums

@[expose] public section

namespace Av1324C30aLB.Triple
noncomputable section

/-- Keep a tree through level m, with its root at level zero. -/
def prune : ℕ → PNode → PNode
  | 0, _ => .node []
  | m + 1, .node C => .node (C.map (prune m))

lemma prune_zero (C : PlaneForest) : prune 0 (.node C) = .node [] := rfl

lemma prune_succ (m : ℕ) (C : PlaneForest) :
    prune (m+1) (.node C) = .node (C.map (prune m)) := rfl

/-- Sum a local child-count statistic over the descendants of the forest. -/
def below (p : ℕ → ℕ) : PlaneForest → ℕ
  | [] => 0
  | .node C :: T => p C.length + below p C + below p T

lemma below_append (p : ℕ → ℕ) (L R : PlaneForest) :
    below p (L ++ R) = below p L + below p R := by
  induction L with
  | nil => simp [below]
  | cons x L ih => cases x; simp only [List.cons_append, below, ih, Nat.add_assoc]

def second (n : ℕ) := min 1 (n-1)
def later (n : ℕ) := n-2

def bonus (p : ℕ → ℕ) (T : PlaneForest) : ℕ := p T.length + below p T

lemma bonus_leaf {C E : PlaneForest} (h : IsLeafAdd C E) :
    bonus second C ≤ bonus second E ∧ bonus later C ≤ bonus later E := by
  induction h <;>
    simp only [bonus, below_append, below, List.length_append, List.length_cons, List.length_nil,
      second, later] at * <;> omega

lemma bonus_sibling {C E : PlaneForest} (h : IsLeafSiblingAdd C E) :
    (bonus second C + 1 ≤ bonus second E ∧ bonus later C ≤ bonus later E) ∨
    (bonus second C ≤ bonus second E ∧ bonus later C + 1 ≤ bonus later E) := by
  induction h <;>
    simp only [bonus, below_append, below, List.length_append, List.length_cons, List.length_nil,
      second, later] at * <;> omega

lemma bonus_third {C E : PlaneForest} (h : IsLeafThirdAdd C E) :
    bonus second C ≤ bonus second E ∧ bonus later C + 1 ≤ bonus later E := by
  induction h <;>
    simp only [bonus, below_append, below, List.length_append, List.length_cons, List.length_nil,
      second, later] at * <;> omega

/-- Contribution guaranteed by the leaves and sibling insertions below the cut. -/
def tilt (d s t : ℝ) : ℕ → PNode → ℝ
  | 0, .node C => d^(PlaneForest.size C) * s^bonus second C * t^bonus later C
  | m + 1, .node C => (C.map (tilt d s t m)).prod

lemma tilt_succ (d s t : ℝ) (m : ℕ) (C : PlaneForest) :
    tilt d s t (m+1) (.node C) = (C.map (tilt d s t m)).prod := rfl

lemma tilt_zero_prod (d s t : ℝ) (C : PlaneForest) :
    d^C.size * s^below second C * t^below later C =
      (C.map (tilt d s t 0)).prod * d^C.length := by
  induction C with
  | nil => simp [below]
  | cons x C ih =>
    obtain ⟨A⟩ := x
    rw [List.map_cons, List.prod_cons, List.length_cons, PlaneForest.size_cons,
      PNode.size_node, below, below, tilt, pow_add d, pow_add d, pow_one,
      pow_add s, pow_add t, pow_succ d C.length]
    unfold bonus
    calc
      _ = (d * d^(PlaneForest.size A) * s^(second A.length + below second A) *
            t^(later A.length + below later A)) *
            (d^(PlaneForest.size C) * s^below second C * t^below later C) := by ring
      _ = _ := by rw [ih]; ring

lemma tilt_zero (d s t : ℝ) (C : PlaneForest) :
    tilt d s t 0 (.node C) = (C.map (fun x => d * tilt d s t 0 x)).prod *
      s^(min 1 (C.length-1)) * t^(C.length-2) := by
  have e : (C.map (fun x => d * tilt d s t 0 x)).prod =
      (C.map (tilt d s t 0)).prod * d^C.length := by
    induction C with
    | nil => simp
    | cons x C ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
        List.length_cons, pow_succ]
      ring
  rw [tilt, bonus, bonus, pow_add, pow_add, e, ← tilt_zero_prod]
  unfold second later
  ring

def project (d s t : ℝ) (m : ℕ) (f : PlaneForest → ℝ) (T : PlaneForest) : ℝ :=
  (T.map (tilt d s t m)).prod * f (T.map (prune m))

variable {d s t : ℝ} {f : PlaneForest → ℝ}

lemma prod_map_nonneg {a : PNode → ℝ} (ha : ∀ x, 0 ≤ a x) (T : PlaneForest) :
    0 ≤ (T.map a).prod := by
  induction T with
  | nil => simp
  | cons x T ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (ha _) ih

lemma tilt_nonneg (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t) (m : ℕ) (x : PNode) : 0 ≤ tilt d s t m x := by
  induction m generalizing x with
  | zero =>
    obtain ⟨C⟩ := x
    rw [tilt]
    exact mul_nonneg (mul_nonneg (pow_nonneg hd.le _) (pow_nonneg (zero_le_one.trans hs) _))
      (pow_nonneg (zero_le_one.trans (hs.trans ht)) _)
  | succ m ih =>
    obtain ⟨C⟩ := x
    rw [tilt_succ]
    exact prod_map_nonneg ih C

lemma tilt_leaf (d s t : ℝ) (m : ℕ) : tilt d s t m (.node []) = 1 := by
  cases m <;> simp [tilt, bonus, below, second, later]

lemma prune_leaf (m : ℕ) : prune m (.node []) = .node [] := by
  cases m <;> rfl

private lemma gain {d s t : ℝ} (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t)
    {C E : PlaneForest} (he : E.size = C.size + 1)
    {a b : ℕ} (h₁ : bonus second C + a ≤ bonus second E)
    (h₂ : bonus later C + b ≤ bonus later E) :
    (s^a * t^b) * d * tilt d s t 0 (.node C) ≤ tilt d s t 0 (.node E) := by
  rw [tilt, tilt, he]
  have ht' := hs.trans ht
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs h₁) (pow_nonneg hd.le (C.size+1)))
    (pow_le_pow_right₀ ht' h₂) (pow_nonneg (zero_le_one.trans ht') _)
    (mul_nonneg (pow_nonneg hd.le _) (pow_nonneg (zero_le_one.trans hs) _)))
  rw [pow_succ, pow_add s, pow_add t]
  ring

lemma tilt_growth (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t) :
    Growth d s t (fun C => tilt d s t 0 (.node C)) where
  nonneg _ := tilt_nonneg hd hs ht _ _
  leaf C E h := by
    obtain ⟨h₁,h₂⟩ := bonus_leaf h
    simpa only [pow_zero, one_mul] using gain hd hs ht h.size (a:=0) (b:=0) h₁ h₂
  sibling C E h := by
    have he := (IsLeafAdd.of_sibling h).size
    rcases bonus_sibling h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simpa only [pow_zero, pow_one, mul_one] using gain hd hs ht he (a:=1) (b:=0) h₁ h₂
    · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hd.le)
        (tilt_nonneg hd hs ht _ _)) ?_
      simpa only [pow_zero, pow_one, one_mul] using gain hd hs ht he (a:=0) (b:=1) h₁ h₂
  third C E h := by
    obtain ⟨h₁,h₂⟩ := bonus_third h
    simpa only [pow_zero, pow_one, one_mul] using gain hd hs ht (third_size h) (a:=0) (b:=1) h₁ h₂

lemma Growth.cell (hf : Growth d s t f) (L R : PlaneForest) :
    Growth d s t (fun C => f (L ++ [.node C] ++ R)) where
  nonneg _ := hf.nonneg _
  leaf C E h := hf.leaf _ _ (IsLeafAdd.inside L R C E h)
  sibling C E h := hf.sibling _ _ (IsLeafSiblingAdd.inside L R C E h)
  third C E h := hf.third _ _ (IsLeafThirdAdd.inside L R C E h)

lemma Growth.scale (hf : Growth d s t f) {a : ℝ} (ha : 0 ≤ a) :
    Growth d s t (fun C => a * f C) where
  nonneg _ := mul_nonneg ha (hf.nonneg _)
  leaf C E h := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.leaf C E h) ha
  sibling C E h := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.sibling C E h) ha
  third C E h := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.third C E h) ha

private lemma Growth.project_of_cell (hf : Growth d s t f) (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t) (m : ℕ)
    (hc : ∀ L R : PlaneForest, Growth d s t (fun C => project d s t m f (L ++ [.node C] ++ R))) :
    Growth d s t (project d s t m f) where
  nonneg T := mul_nonneg (prod_map_nonneg (tilt_nonneg hd hs ht _) T) (hf.nonneg _)
  leaf _ _ h := by
    cases h with
    | root A B =>
      simp only [project, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, tilt_leaf, prune_leaf, mul_one]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hf.leaf _ _ (IsLeafAdd.root _ _))
        (mul_nonneg (prod_map_nonneg (tilt_nonneg hd hs ht m) A)
          (prod_map_nonneg (tilt_nonneg hd hs ht m) B))
    | inside A B C E h => exact (hc A B).leaf C E h
  sibling _ _ h := by
    cases h with
    | sib A B =>
      simp only [project, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, tilt_leaf, prune_leaf, mul_one]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hf.sibling _ _ (IsLeafSiblingAdd.sib _ _))
        (mul_nonneg (prod_map_nonneg (tilt_nonneg hd hs ht m) A)
          (prod_map_nonneg (tilt_nonneg hd hs ht m) B))
    | inside A B C E h => exact (hc A B).sibling C E h
  third _ _ h := by
    cases h with
    | sib A B =>
      simp only [project, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, tilt_leaf, prune_leaf, mul_one]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hf.third _ _ (IsLeafThirdAdd.sib _ _))
        (mul_nonneg (prod_map_nonneg (tilt_nonneg hd hs ht m) A)
          (prod_map_nonneg (tilt_nonneg hd hs ht m) B))
    | inside A B C E h => exact (hc A B).third C E h

lemma Growth.projected (hf : Growth d s t f) (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t) (m : ℕ) :
    Growth d s t (project d s t m f) := by
  induction m generalizing f with
  | zero =>
    apply hf.project_of_cell hd hs ht
    intro L R
    let a := (L.map (tilt d s t 0)).prod * (R.map (tilt d s t 0)).prod *
      f (L.map (prune 0) ++ [.node []] ++ R.map (prune 0))
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg (prod_map_nonneg (tilt_nonneg hd hs ht _) L)
      (prod_map_nonneg (tilt_nonneg hd hs ht _) R)) (hf.nonneg _)
    have eq : (fun C => project d s t 0 f (L ++ [.node C] ++ R)) =
        fun C => a * tilt d s t 0 (.node C) := by
      funext C
      simp only [project, a, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, prune_zero]
      ring
    rw [eq]
    exact (tilt_growth hd hs ht).scale ha
  | succ m ih =>
    apply hf.project_of_cell hd hs ht
    intro L R
    let a := (L.map (tilt d s t (m+1))).prod * (R.map (tilt d s t (m+1))).prod
    let g := fun C => f (L.map (prune (m+1)) ++ [.node C] ++ R.map (prune (m+1)))
    have ha : 0 ≤ a := mul_nonneg (prod_map_nonneg (tilt_nonneg hd hs ht _) L)
      (prod_map_nonneg (tilt_nonneg hd hs ht _) R)
    have hg : Growth d s t g := hf.cell _ _
    have eq : (fun C => project d s t (m+1) f (L ++ [.node C] ++ R)) =
        fun C => a * project d s t m g C := by
      funext C
      simp only [project, a, g, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, prune_succ, tilt_succ]
      ring
    rw [eq]
    exact (ih hg).scale ha

/-- Replace each tree under an arbitrary surrounding forest by a one-tree estimate. -/
lemma Growth.splice (hf : Growth d s t f) {a : PNode → ℝ} {b : PNode → PNode}
    (ha : ∀ x, 0 ≤ a x) (T : PlaneForest)
    (h : ∀ x ∈ T, ∀ g : PNode → ℝ, Growth d s t (fun C => g (.node C)) →
      a x * g (b x) ≤ g x) :
    (T.map a).prod * f (T.map b) ≤ f T := by
  induction T generalizing f with
  | nil => simp
  | cons x T ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (hf.cons (b x))
      (fun u hu => h u (List.mem_cons_of_mem x hu))) (ha _)).trans ?_
    exact h x List.mem_cons_self (fun x => f (x :: T)) (hf.cell [] T)

lemma Growth.bare (hf : Growth d s t f) (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t) (n : ℕ) :
    d^n * s^(second n) * t^(later n) * f [] ≤ f (List.replicate n (.node [])) := by
  induction n with
  | zero => simp [second, later]
  | succ n ih =>
    cases n with
    | zero => simpa [second, later] using hf.leaf _ _ (IsLeafAdd.root [] [])
    | succ n =>
      cases n with
      | zero =>
        have h := hf.sibling _ _ (IsLeafSiblingAdd.sib [] [])
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ih
          (mul_nonneg (zero_le_one.trans hs) hd.le)).trans h)
        norm_num [second, later]
        ring
      | succ n =>
        have h := hf.third _ _ (IsLeafThirdAdd.sib [] (List.replicate n (.node [])))
        rw [List.replicate_succ, List.replicate_succ] at ih
        rw [List.replicate_succ, List.replicate_succ, List.replicate_succ]
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ih
          (mul_nonneg (zero_le_one.trans (hs.trans ht)) hd.le)).trans h)
        rw [show second (n+1+1+1) = 1 by unfold second; omega,
            show second (n+1+1) = 1 by unfold second; omega,
            show later (n+1+1+1) = n+1 by unfold later; omega,
            show later (n+1+1) = n by unfold later; omega,
            pow_succ d (n+1+1), pow_succ t]
        ring

private lemma node_bound {T : PlaneForest} {x : PNode} (ht : x ∈ T) :
    x.size ≤ T.size := by
  induction T with
  | nil => simp at ht
  | cons u U ih =>
    rw [PlaneForest.size_cons]
    rcases List.mem_cons.mp ht with h | h
    · rw [h]; omega
    · have := ih h
      omega

/-- Create the whole row of sibling leaves before populating any child. -/
lemma Growth.from_empty (hf : Growth d s t f) (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t)
    (T : PlaneForest) : tilt d s t 0 (.node T) * f [] ≤ f T := by
  induction hsize : T.size using Nat.strong_induction_on generalizing f T with
  | ind n ih =>
    have h : ∀ x ∈ T, ∀ g : PNode → ℝ, Growth d s t (fun C => g (.node C)) →
        tilt d s t 0 x * g (prune 0 x) ≤ g x := by
      rintro ⟨C⟩ ht g hg
      have hle := node_bound ht
      rw [PNode.size_node] at hle
      exact ih (PlaneForest.size C) (by omega) hg C rfl
    have e : T.map (prune 0) = List.replicate T.length (.node []) := by
      clear h ih hsize
      induction T with
      | nil => rfl
      | cons x T ih => rw [List.map_cons, List.length_cons, List.replicate_succ, ih]; rfl
    refine le_trans ?_ (hf.splice (tilt_nonneg hd hs ht _) T h)
    rw [e, tilt, bonus, bonus, pow_add s, pow_add t]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf.bare hd hs ht T.length)
      (prod_map_nonneg (tilt_nonneg hd hs ht _) T))
    simp only [← mul_assoc, ← tilt_zero_prod]
    ring

theorem Growth.project_le (hf : Growth d s t f) (hd : 0 < d) (hs : 1 ≤ s) (ht : s ≤ t)
    (m : ℕ) (T : PlaneForest) : project d s t m f T ≤ f T := by
  induction m generalizing f T with
  | zero =>
    refine hf.splice (b := prune 0) (tilt_nonneg hd hs ht 0) T ?_
    rintro ⟨C⟩ _ g hg
    exact hg.from_empty hd hs ht C
  | succ m ih =>
    refine hf.splice (b := prune (m+1)) (tilt_nonneg hd hs ht (m+1)) T ?_
    rintro ⟨C⟩ _ g hg
    exact ih hg C

lemma mapped_eq (d s t : ℝ) {m : ℕ} {T : PlaneForest} (hT : T.size ≤ m) :
    (T.map (tilt d s t m)).prod = 1 ∧ T.map (prune m) = T := by
  induction m generalizing T with
  | zero =>
    cases T with
    | nil => simp
    | cons x T => obtain ⟨C⟩ := x; rw [PlaneForest.size_cons, PNode.size_node] at hT; omega
  | succ m ih =>
    induction T with
    | nil => simp
    | cons x T iht =>
      obtain ⟨C⟩ := x
      rw [PlaneForest.size_cons, PNode.size_node] at hT
      obtain ⟨ht, hp⟩ := ih (T := C) (by omega)
      obtain ⟨ht', hp'⟩ := iht (by omega)
      rw [List.map_cons, List.map_cons, List.prod_cons, tilt_succ, prune_succ, ht, hp, ht', hp']
      simp

theorem project_eq {m : ℕ} {T : PlaneForest} (f : PlaneForest → ℝ) (hT : T.size ≤ m) :
    project d s t m f T = f T := by
  obtain ⟨ht, hp⟩ := mapped_eq d s t hT
  rw [project, ht, hp, one_mul]

end
end Av1324C30aLB.Triple
