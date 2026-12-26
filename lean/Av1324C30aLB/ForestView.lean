module

public import Av1324C30aLB.SmallForestCheck

/-!
A random-access interface for kernel verification of large forest tables.
Each lookup is proved equal to the corresponding list entry, including
for Cartesian products. Checking a page never has to force earlier pages.
-/

@[expose] public section
namespace Av1324C30aLB

structure View (α : Type) where
  data : List α
  size : Nat
  read : Nat → Option α
  size_ok : data.length = size
  read_ok : ∀ i, data[i]? = read i

namespace View
variable {α β γ : Type}

def leaf (n : Nat) (xs : List α) (h : xs.length = n) : View α :=
  ⟨xs, n, fun i => xs[i]?, h, fun _ => rfl⟩

def nil : View α := leaf 0 [] rfl

def join (x y : View α) : View α where
  data := x.data ++ y.data
  size := x.size + y.size
  read i := if i < x.size then x.read i else y.read (i-x.size)
  size_ok := by rw [List.length_append,x.size_ok,y.size_ok]
  read_ok i := by
    by_cases hi : i < x.size
    · rw [ite_eq_left hi,List.getElem?_append_left (by rwa [x.size_ok]),x.read_ok]
    · rw [ite_eq_right hi,List.getElem?_append_right (by rw [x.size_ok]; omega),x.size_ok,y.read_ok]

def map (x : View α) (f : α → β) : View β where
  data := x.data.map f
  size := x.size
  read i := (x.read i).map f
  size_ok := by rw [List.length_map,x.size_ok]
  read_ok i := by rw [List.getElem?_map,x.read_ok]

private theorem product_get (xs : List α) (ys : List β) (f : α → β → γ) (i : Nat) :
    (xs.flatMap fun x => ys.map (f x))[i]? =
      xs[i / ys.length]?.bind fun x => ys[i % ys.length]?.map (f x) := by
  by_cases h : 0 < ys.length
  · induction xs generalizing i with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons]
      by_cases hi : i < ys.length
      · rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map,
          Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
        rfl
      · have lo := Nat.le_of_not_lt hi
        rw [List.getElem?_append_right (by rwa [List.length_map]), List.length_map,
          Nat.div_eq_sub_div h lo, Nat.mod_eq_sub_mod lo, List.getElem?_cons_succ, ih]
  · have he : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst ys
    simp

def cross (x : View α) (y : View β) (f : α → β → γ) : View γ where
  data := x.data.flatMap fun a => y.data.map (f a)
  size := x.size * y.size
  read i := (x.read (i / y.size)).bind fun a => (y.read (i % y.size)).map (f a)
  size_ok := by
    rw [← x.size_ok,← y.size_ok]
    induction x.data with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
  read_ok i := by
    simp only [product_get, y.size_ok, x.read_ok, y.read_ok]

def products (m : Nat) (x : List (View α)) (y : List (View β)) (f : α → β → γ) : View γ :=
  (List.range m).foldr (fun j acc =>
    ((x.getD j nil).cross (y.getD (m-1-j) nil) f).join acc) nil

theorem products_data (m : Nat) (x : List (View α)) (y : List (View β)) (f : α → β → γ) :
    (products m x y f).data =
      (List.range m).flatMap fun j =>
        (x.getD j nil).data.flatMap fun a => (y.getD (m-1-j) nil).data.map (f a) := by
  unfold products
  induction List.range m with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldr_cons,List.flatMap_cons]
    exact congrArg (List.append _) ih

theorem getD_data (xs : List (View α)) (j : Nat) :
    (xs.getD j nil).data = (xs.map View.data).getD j [] := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem products_eq (m : Nat) (x : List (View α)) (y : List (View β)) (f : α → β → γ) :
    (products m x y f).data =
      (List.range m).flatMap fun j =>
        ((x.map View.data).getD j []).flatMap fun a => ((y.map View.data).getD (m-1-j) []).map (f a) := by
  simp only [products_data, getD_data]

/-- A lookup paired with the precise literal list that it indexes. -/
structure Link (xs : List α) where
  view : View α
  ok : view.data = xs

def Link.leaf (n : Nat) (xs : List α) (h : xs.length = n) : Link xs :=
  ⟨View.leaf n xs h, rfl⟩

def Link.join {xs ys : List α} (x : Link xs) (y : Link ys) : Link (xs ++ ys) :=
  ⟨View.join x.view y.view, congrArg₂ List.append x.ok y.ok⟩

theorem map_data (x : View α) (f : α → β) : (x.map f).data = x.data.map f := rfl

def all (test : Nat → Bool) (start len : Nat) : Prop :=
  (List.range' start len).all test = true

theorem merge {test : Nat → Bool} {start n m : Nat} (u : all test start n)
    (v : all test (start+n) m) : all test start (n+m) := by
  simp only [all, List.all_eq_true, List.mem_range'_1] at *
  intro i hi
  by_cases h : i < start+n
  · exact u i (by omega)
  · exact v i (by omega)

def same [BEq α] (x y : View α) (i : Nat) : Bool := x.read i == y.read i

theorem equal [BEq α] [LawfulBEq α] {x y : View α} {n : Nat} (h : all (same x y) 0 n)
    (hx : x.size = n) (hy : y.size = n) : x.data = y.data := by
  simp only [all, List.all_eq_true, List.mem_range'_1, same, beq_iff_eq] at h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [x.read_ok, y.read_ok]
    exact h i (by omega)
  · rw [List.getElem?_eq_none (by rw [x.size_ok,hx]; omega),
        List.getElem?_eq_none (by rw [y.size_ok,hy]; omega)]

def passes (x : View α) (p : α → Bool) (i : Nat) : Bool :=
  match x.read i with
  | some item => p item
  | none => false

theorem passed {x : View α} {p : α → Bool} {n : Nat} (h : all (passes x p) 0 n)
    (hx : x.size = n) : x.data.all p = true := by
  simp only [all, List.all_eq_true, List.mem_range'_1] at h
  refine List.all_eq_true.mpr ?_
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  have h1 := h i (by rw [x.size_ok,hx] at hi; omega)
  rwa [passes, ← x.read_ok, List.getElem?_eq_getElem hi] at h1

end View
end Av1324C30aLB
