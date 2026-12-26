module
public import Av1324C30aLB.SmallForestCheck

@[expose] public section
namespace Av1324C30aLB.Keys

/-- Encode a finite list without any external bound on the entries. -/
def encode : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.pair x (encode xs) + 1

theorem encode_injective : Function.Injective encode := by
  intro x y
  induction x generalizing y with
  | nil => cases y <;> simp [encode]
  | cons a x ih =>
    cases y with
    | nil => simp [encode]
    | cons b y =>
      simp only [encode, Nat.add_right_cancel_iff, Nat.pair_eq_pair, List.cons.injEq]
      exact fun h => ⟨h.1, ih h.2⟩

def key : PlaneForest → List Nat
  | [] => []
  | .node c :: t => encode (key c) :: key t

lemma key_append (a b : PlaneForest) : key (a++b) = key a ++ key b := by
  induction a with
  | nil => simp [key]
  | cons x xs ih => cases x; simp only [List.cons_append,key,ih]

theorem key_injective : Function.Injective key := by
  intro x
  induction x using key.induct with
  | case1 =>
    intro y h
    cases y with
    | nil => rfl
    | cons y ys => cases y; simp [key] at h
  | case2 c t ihc iht =>
    intro y h
    cases y with
    | nil => simp [key] at h
    | cons z zs =>
      cases z with
      | node cs =>
        simp only [key,List.cons.injEq] at h
        rw [ihc (encode_injective h.1),iht h.2]

abbrev Tag := List Nat × List Nat
def tag (x : PlaneForest) : Tag := (key x,key x.mirror)
def branch (a b : Tag) : Tag := (a.1 ++ [encode b.1],encode b.2 :: a.2)

theorem tag_append (a b : PlaneForest) : tag (a.appendNode b) = branch (tag a) (tag b) := by
  simp [tag,PlaneForest.appendNode,branch,PlaneForest.mirror_append,
    key_append,PNode.mirror,PlaneForest.mirror,key]

def generated (T : List (List Tag)) (m : Nat) :=
  (List.range (m+1)).flatMap fun j =>
    (T.getD j []).flatMap fun a => (T.getD (m-j) []).map fun b => branch a b

theorem tag_table (T : List (List Tag)) {n : Nat} (h0 : T.getD 0 [] = [([],[])])
    (hs : ∀ k, k < n → T.getD (k+1) [] = generated T k) :
    ∀ k ≤ n, List.Forall₂ (fun f t => tag f = t) (canonForests k) (T.getD k []) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      rw [canonForests,h0]
      exact List.Forall₂.cons (by simp [tag,key,PlaneForest.mirror]) List.Forall₂.nil
    | succ k =>
      rw [canonForests_succ,hs k (by omega),generated]
      refine forall₂_flatMap_range fun j hj => ?_
      refine forall₂_flatMap (ih j (by omega) (by omega)) fun L a e => ?_
      refine forall₂_map (ih (k-j) (by omega) (by omega)) fun C b h => ?_
      exact (tag_append _ _).trans (congrArg₂ branch e h)

abbrev Source := List (List (List Nat × Int))

def ask (pages : Source) (z : (Tag × Int) × Nat × Nat) : Bool :=
  let loc := z.2
  if h : loc.1 < pages.length then
    let page := pages[loc.1]
    if h' : loc.2 < page.length then
      page[loc.2] == (z.1.1.2, z.1.2)
    else false
  else false

theorem ask_implies {pages : Source} {z : (Tag × Int) × Nat × Nat}
    (h : ask pages z) : (z.1.1.2,z.1.2) ∈ pages.flatten := by
  simp only [ask] at h
  split at h
  · split at h
    · rename_i hi hj
      rw [← beq_iff_eq.mp h]
      exact List.mem_flatten.mpr ⟨_,List.getElem_mem hi,List.getElem_mem hj⟩
    · contradiction
  · contradiction

theorem mirror {P : PlaneForest → Int → Prop} {F : List PlaneForest} {K : List Tag}
    {R M : List Int} {I : List (Nat × Nat)} {pages : Source}
    (tags : List.Forall₂ (fun x t => tag x = t) F K) (src : List.Forall₂ P F R)
    (table : pages.flatten = K.zipWith (fun t r => (t.1, r)) R)
    (hlen : K.length = M.length ∧ K.length = I.length)
    (h : ((K.zip M).zip I).all (ask pages)) :
    List.Forall₂ (fun f v => P f.mirror v) F M := by
  have tk := forall₂_iff_get.mp tags
  have sr := forall₂_iff_get.mp src
  refine forall₂_iff_get.mpr ⟨by omega,?_⟩
  intro j hj hm
  have hjk : j < K.length := by omega
  have hz : j < ((K.zip M).zip I).length := by simp only [List.length_zip]; omega
  have w := ask_implies (List.all_eq_true.mp h _ (List.getElem_mem hz))
  rw [table,List.getElem_zip,List.getElem_zip] at w
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp w
  simp only [List.length_zipWith] at hi
  rw [List.getElem_zipWith] at eq
  have hif : i < F.length := by omega
  have first : K[i]'(by omega) = tag F[i] := (tk.2 i hif (by omega)).symm
  have second : K[j] = tag F[j] := (tk.2 j hj hjk).symm
  rw [first,second] at eq
  have e : F[i] = F[j].mirror := key_injective (congrArg Prod.fst eq)
  have v : R[i]'(by omega) = M[j] := congrArg Prod.snd eq
  rw [← e,← v]
  exact sr.2 i hif (by omega)

end Av1324C30aLB.Keys
