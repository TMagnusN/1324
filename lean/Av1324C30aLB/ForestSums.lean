module

public import Av1324C30aLB.Harris

@[expose] public section

namespace Av1324C30aLB.Branched
noncomputable section

/-- A test function may lose a factor d on one new leaf. When a pair of
    consecutive sibling leaves is inserted, it earns a further factor s. -/
structure Growth (d s : ℝ) (f : PlaneForest → ℝ) : Prop where
  nonneg : ∀ T, 0 ≤ f T
  leaf : ∀ F G, IsLeafAdd F G → d * f F ≤ f G
  sibling : ∀ F G, IsLeafSiblingAdd F G → s * d * f F ≤ f G

variable {d s w : ℝ} {f g : PlaneForest → ℝ}

lemma Growth.grow (hf : Growth d s f) (hd : 0 < d) {F G : PlaneForest}
    (h : IsLeafAddStar F G) : d^G.size * f F ≤ d^F.size * f G := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    rw [hs.size, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih hd.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.leaf _ _ hs) (by positivity)

lemma Growth.populate (hf : Growth d s f) (hd : 0 < d) (L C R : PlaneForest) :
    d^(PlaneForest.size C) * f (L ++ [PNode.node []] ++ R) ≤ f (L ++ [PNode.node C] ++ R) := by
  have h := IsLeafAddStar.append_right R
    (IsLeafAddStar.append_left L (IsLeafAddStar.inside (isLeafAddStar_nil C)))
  have he : PlaneForest.size (L ++ [PNode.node C] ++ R) = PlaneForest.size (L ++ [PNode.node []] ++ R) + (PlaneForest.size C) := by
    simp only [PlaneForest.size_append, PlaneForest.size_cons, PNode.size_node,
      PlaneForest.size_nil]
    omega
  have hfg := hf.grow hd h
  rw [he, pow_add, mul_assoc] at hfg
  exact le_of_mul_le_mul_left hfg (pow_pos hd _)

lemma Growth.one (hf : Growth d s f) (hd : 0 < d) (t : PNode) (T : PlaneForest) :
    d^t.size * f T ≤ f (t :: T) := by
  obtain ⟨C⟩ := t
  rw [PNode.size_node, pow_add, pow_one, mul_comm d, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hf.leaf _ _ (IsLeafAdd.root [] T))
    (pow_pos hd (PlaneForest.size C)).le).trans (hf.populate hd [] C T)

/-- Insert two bare leaves before populating their descendant forests. -/
lemma Growth.two (hf : Growth d s f) (hd : 0 < d) (hs : 0 ≤ s)
    (t u : PNode) (T : PlaneForest) :
    s * (d^t.size * (d^u.size * f T)) ≤ f (t :: u :: T) := by
  obtain ⟨C⟩ := t
  obtain ⟨E⟩ := u
  have h₁ : d * f T ≤ f (.node [] :: T) := hf.leaf _ _ (IsLeafAdd.root [] T)
  have h₂ : s * d * f (.node [] :: T) ≤ f (.node [] :: .node [] :: T) :=
    hf.sibling _ _ (IsLeafSiblingAdd.sib [] T)
  have h₃ : d^(PlaneForest.size C) * f (.node [] :: .node [] :: T) ≤ f (.node C :: .node [] :: T) :=
    hf.populate hd [] C (.node [] :: T)
  have h₄ : d^(PlaneForest.size E) * f (.node C :: .node [] :: T) ≤ f (.node C :: .node E :: T) :=
    hf.populate hd [PNode.node C] E T
  rw [PNode.size_node, PNode.size_node, pow_add, pow_add, pow_one]
  calc
    _ = d^(PlaneForest.size E) * (d^(PlaneForest.size C) * (s * d * (d * f T))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h₁ (mul_nonneg hs hd.le)).trans h₂)
        (pow_pos hd (PlaneForest.size C)).le).trans h₃) (pow_pos hd (PlaneForest.size E)).le).trans h₄

lemma Growth.cons (hf : Growth d s f) (t : PNode) : Growth d s (fun T => f (t :: T)) where
  nonneg _ := hf.nonneg _
  leaf _ _ h := hf.leaf _ _ (h.append_left [t])
  sibling _ _ h := hf.sibling _ _ (h.append_left [t])

/-- Forests of exactly n trees, all drawn from a finite set. -/
def forests (A : Finset PNode) : ℕ → Finset PlaneForest
  | 0 => {[]}
  | n + 1 => (A ×ˢ forests A n).image fun x => x.1 :: x.2

lemma mem_forests (A : Finset PNode) (n : ℕ) (T : PlaneForest) :
    T ∈ forests A n ↔ T.length = n ∧ ∀ t ∈ T, t ∈ A := by
  induction n generalizing T with
  | zero => cases T <;> simp [forests]
  | succ n ih =>
    cases T with
    | nil => simp [forests]
    | cons t T =>
      simp only [forests, Finset.mem_image, Finset.mem_product, List.length_cons,
        Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨⟨u, U⟩, ⟨hu, hU⟩, h⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨((ih U).mp hU).1, hu, ((ih U).mp hU).2⟩
      · rintro ⟨hT, ht, h⟩
        exact ⟨(t, T), ⟨ht, (ih T).mpr ⟨hT, h⟩⟩, rfl⟩

def mass (w : ℝ) (A : Finset PNode) := ∑ t ∈ A, w^t.size

def listSum (w : ℝ) (A : Finset PNode) (n : ℕ) (f : PlaneForest → ℝ) :=
  ∑ T ∈ forests A n, w^T.size * f T

variable {A : Finset PNode}

lemma mass_nonneg (hw : 0 ≤ w) (A : Finset PNode) : 0 ≤ mass w A :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hw _

lemma listSum_zero (w : ℝ) (A : Finset PNode) (f : PlaneForest → ℝ) :
    listSum w A 0 f = f [] := by simp [listSum, forests]

lemma listSum_nonneg (hw : 0 ≤ w) (A : Finset PNode) (n : ℕ)
    (hf : ∀ T, 0 ≤ f T) : 0 ≤ listSum w A n f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hw _) (hf _)

lemma listSum_succ (w : ℝ) (A : Finset PNode) (n : ℕ) (f : PlaneForest → ℝ) :
    listSum w A (n + 1) f = ∑ t ∈ A, w^t.size * listSum w A n (fun T => f (t :: T)) := by
  unfold listSum
  have hi : Function.Injective (fun x : PNode × PlaneForest => x.1 :: x.2) := by
    rintro ⟨t, T⟩ ⟨u, U⟩ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  rw [forests, Finset.sum_image hi.injOn, Finset.sum_product]
  simp only [PlaneForest.size_cons, pow_add, mul_assoc, Finset.mul_sum]

lemma listSum_const (w : ℝ) (A : Finset PNode) (n : ℕ) :
    listSum w A n (fun _ => 1) = (mass w A)^n := by
  induction n with
  | zero => simp [listSum_zero]
  | succ n ih =>
    rw [listSum_succ]
    simp_rw [ih]
    rw [← Finset.sum_mul, pow_succ']
    rfl

lemma listSum_power (v w : ℝ) (A : Finset PNode) (n : ℕ) :
    listSum w A n (fun T => v^T.size) = (mass (w * v) A)^n := by
  rw [← listSum_const]
  simp only [listSum, mul_pow, mul_one]

lemma Growth.mean (hf : Growth d s f) (hw : 0 ≤ w) (A : Finset PNode) (n : ℕ) :
    Growth d s (fun C => listSum w A n fun T => f (.node C :: T)) where
  nonneg _ := listSum_nonneg hw _ _ (fun _ => hf.nonneg _)
  leaf C E h := by
    simp only [listSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.leaf _ _ (IsLeafAdd.inside [] T C E h)) (by positivity)
  sibling C E h := by
    simp only [listSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hf.sibling _ _ (IsLeafSiblingAdd.inside [] T C E h)) (by positivity)

/-- Association in the one-tree measure. -/
def Associated (d s w : ℝ) (A : Finset PNode) : Prop :=
  ∀ f g : PNode → ℝ, Growth d s (fun C => f (.node C)) →
    Growth d s (fun C => g (.node C)) →
    (∑ t ∈ A, w^t.size * f t) * (∑ t ∈ A, w^t.size * g t) ≤
      mass w A * ∑ t ∈ A, w^t.size * (f t * g t)

/-- Tensorization over an ordered list of trees. -/
lemma Associated.list (ha : Associated d s w A) (hw : 0 ≤ w) (n : ℕ)
    (hf : Growth d s f) (hg : Growth d s g) :
    listSum w A n f * listSum w A n g ≤
      mass w A ^ n * listSum w A n (fun T => f T * g T) := by
  induction n generalizing f g with
  | zero => simp [listSum_zero]
  | succ n ih =>
    rw [listSum_succ, listSum_succ, listSum_succ, pow_succ', mul_assoc]
    refine (ha (fun t => listSum w A n (fun T => f (t :: T)))
      (fun t => listSum w A n (fun T => g (t :: T)))
      (hf.mean hw A n) (hg.mean hw A n)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hw A)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [mul_left_comm ((mass w A)^n)]
    exact mul_le_mul_of_nonneg_left (ih (hf.cons t) (hg.cons t)) (pow_nonneg hw _)

end
end Av1324C30aLB.Branched
