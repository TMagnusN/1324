module

public import Av1324C30aLB.SmallForestCheck

@[expose] public section

namespace Av1324C30aLB.Keys

/- Store the parenthesis word of a forest in an integer. Its length is
   known from the level, so leading zeroes never cause a collision. -/

def pack : List Bool → ℕ
  | [] => 0
  | b :: xs => (if b then 1 else 0) + 2 * pack xs

lemma pack_append (xs ys : List Bool) :
    pack (xs ++ ys) = pack xs + 2 ^ xs.length * pack ys := by
  induction xs with
  | nil => simp [pack]
  | cons b xs ih =>
    simp only [List.cons_append, pack, List.length_cons, ih, pow_succ]
    ring

lemma pack_injective {x y : List Bool} (len : x.length = y.length)
    (eq : pack x = pack y) : x = y := by
  induction x generalizing y with
  | nil => simpa using len.symm
  | cons b xs ih =>
    cases y with
    | nil => simp at len
    | cons c ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      rw [pack, pack] at eq
      cases b <;> cases c <;> simp at eq ⊢ <;> first | exact ih len (by omega) | omega

lemma word_append (x y : PlaneForest) :
    encodeForest (x ++ y) = encodeForest x ++ encodeForest y := by
  induction x with
  | nil => simp [encodeForest]
  | cons b xs ih => simp only [List.cons_append, encodeForest, ih, List.append_assoc]

abbrev Tag := ℕ × ℕ

def tag (F : PlaneForest) : Tag :=
  (pack (encodeForest F), pack (encodeForest F.mirror))

def branch (j k : ℕ) (a b : Tag) : Tag :=
  (a.1 + 4^j * (1 + 2 * b.1), 1 + 2 * (b.2 + 4^k * (2 * a.2)))

lemma tag_append (F G : PlaneForest) :
    tag (F.appendNode G) = branch F.size G.size (tag F) (tag G) := by
  have pow4 (T : PlaneForest) : 2 ^ (encodeForest T).length = 4 ^ T.size := by
    rw [length_encodeForest, pow_mul]
    rfl
  simp only [tag, PlaneForest.appendNode, PlaneForest.mirror_append, word_append,
    PlaneForest.mirror, PNode.mirror, encodeForest, encodeNode, List.append_nil,
    List.nil_append, List.cons_append, pack_append, pack, pow4,
    PlaneForest.size_mirror, branch]
  simp
  rw [pow_succ, pow4, PlaneForest.size_mirror]
  ring

def generated (T : List (List Tag)) (m : ℕ) :=
  (List.range (m+1)).flatMap fun j =>
    (T.getD j []).flatMap fun a => (T.getD (m-j) []).map fun b => branch j (m-j) a b

theorem tag_table (T : List (List Tag)) {n : ℕ} (h0 : T.getD 0 [] = [(0,0)])
    (hs : ∀ k, k < n → T.getD (k+1) [] = generated T k) :
    ∀ k ≤ n, List.Forall₂ (fun f t => tag f = t) (canonForests k) (T.getD k []) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      rw [canonForests,h0]
      exact List.Forall₂.cons rfl List.Forall₂.nil
    | succ k =>
      rw [canonForests_succ,hs k (by omega),generated]
      refine forall₂_flatMap_range fun j hj => ?_
      refine forall₂_flatMap_mem (ih j (by omega) (by omega)) fun L a hL e => ?_
      refine forall₂_map_mem (ih (k-j) (by omega) (by omega)) fun C b hC h => ?_
      rw [tag_append, size_of_mem_canonForests _ _ hL, size_of_mem_canonForests _ _ hC, e, h]

/- The search indices are hints. Every successful lookup returns a pair
   in the original row, regardless of how the tree was partitioned. -/

abbrev Entry := ℕ × Int

inductive Index where
  | leaf (rows : List Entry)
  | fork (cut : ℕ) (left right : Index)

def Index.rows : Index → List Entry
  | .leaf xs => xs
  | .fork _ l r => l.rows ++ r.rows

def Index.lookup : Index → ℕ → Option Entry
  | .leaf xs, i => xs[i]?
  | .fork k l r, i => if i < k then l.lookup i else r.lookup (i-k)

lemma Index.mem {t : Index} {i : ℕ} {x : Entry} (h : t.lookup i = some x) :
    x ∈ t.rows := by
  induction t generalizing i with
  | leaf xs =>
    rw [Index.lookup] at h
    exact List.mem_of_getElem? h
  | fork k l r hl hr =>
    rw [Index.rows, List.mem_append]
    rw [Index.lookup] at h
    split at h
    · exact .inl (hl h)
    · exact .inr (hr h)

def entries (keys : List Tag) (values : List Int) :=
  keys.zipWith (fun t x => (t.1, x)) values

def Built (keys : List Tag) (values : List Int) (t : Index) : Prop :=
  keys.length = values.length ∧ t.rows = entries keys values

theorem buildLeaf {xs : List Tag} {v : List Int} (h : xs.length = v.length) :
    Built xs v (.leaf (entries xs v)) := ⟨h, rfl⟩

theorem buildFork {xs ys : List Tag} {u v : List Int} {l r : Index} (cut : ℕ)
    (a : Built xs u l) (b : Built ys v r) : Built (xs ++ ys) (u ++ v) (.fork cut l r) := by
  refine ⟨by simp only [List.length_append, a.1, b.1], ?_⟩
  rw [Index.rows, a.2, b.2]
  simp only [entries, List.zipWith_append a.1]

abbrev Loc := ℕ × ℕ

def found (t : Index) (z : (Tag × Int) × Loc) : Bool :=
  t.lookup (z.2.1 * 32 + z.2.2) == some (z.1.1.2, z.1.2)

def Matched (t : Index) (tags : List Tag) (values : List Int) (pos : List Loc) : Prop :=
  tags.length = values.length ∧ tags.length = pos.length ∧
    ((tags.zip values).zip pos).all (found t) = true

theorem matchJoin {t : Index} {xs ys : List Tag} {u v : List Int} {i j : List Loc}
    (a : Matched t xs u i) (b : Matched t ys v j) :
    Matched t (xs ++ ys) (u ++ v) (i ++ j) := by
  obtain ⟨ax, ai, ap⟩ := a
  obtain ⟨by', bj, bp⟩ := b
  have h : (xs.zip u).length = i.length := by simp [ax, ax.symm.trans ai]
  refine ⟨by simp only [List.length_append, ax, by'], by simp only [List.length_append, ai, bj], ?_⟩
  rw [List.zip_append ax, List.zip_append h, List.all_append, ap, bp]
  rfl

theorem finish {P : PlaneForest → Int → Prop} {n : ℕ} {K : List Tag}
    {R M : List Int} {I : List Loc} {t : Index}
    (tags : List.Forall₂ (fun x v => tag x = v) (canonForests n) K)
    (src : List.Forall₂ P (canonForests n) R) (table : Built K R t)
    (checks : Matched t K M I) :
    List.Forall₂ (fun f v => P f.mirror v) (canonForests n) M := by
  obtain ⟨h₁, h₂, h₃⟩ := checks
  have tk := forall₂_iff_get.mp tags
  have sr := forall₂_iff_get.mp src
  refine forall₂_iff_get.mpr ⟨by omega, ?_⟩
  intro j hj hm
  have hz : j < ((K.zip M).zip I).length := by simp only [List.length_zip]; omega
  have h := List.all_eq_true.mp h₃ _ (List.getElem_mem hz)
  rw [found, beq_iff_eq, List.getElem_zip, List.getElem_zip] at h
  have w := Index.mem h
  rw [table.2, entries] at w
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp w
  simp only [List.length_zipWith] at hi
  rw [List.getElem_zipWith] at eq
  have hif : i < (canonForests n).length := by omega
  rw [← tk.2 i hif (by omega), ← tk.2 j hj (by omega)] at eq
  have hlen : (encodeForest (canonForests n)[i]).length =
      (encodeForest (canonForests n)[j].mirror).length := by
    rw [length_encodeForest, length_encodeForest, PlaneForest.size_mirror,
      size_of_mem_canonForests _ _ (List.getElem_mem hif),
      size_of_mem_canonForests _ _ (List.getElem_mem hj)]
  have hf : (canonForests n)[i] = (canonForests n)[j].mirror :=
    encodeForest_injective (pack_injective hlen (congrArg Prod.fst eq))
  have hv : R[i]'(by omega) = M[j] := congrArg Prod.snd eq
  rw [← hf, ← hv]
  exact sr.2 i hif (by omega)

end Av1324C30aLB.Keys
