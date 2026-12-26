module
public import Av1324C30aLB.SmallForestCheck

@[expose] public section
namespace Av1324C30aLB.Chunks
variable {α : Type}

/-- The arguments of each check record the starting index and length. -/
def every (xs : List α) (p : α → Bool) (start len : Nat) :=
  ((xs.drop start).take len).all p = true

def same (xs ys : List α) (start len : Nat) :=
  (xs.drop start).take len = (ys.drop start).take len

lemma joinEvery {xs : List α} {p : α → Bool} {i n m : Nat}
    (h : every xs p i n) (g : every xs p (i+n) m) : every xs p i (n+m) := by
  unfold every at *
  rw [List.take_add,List.drop_drop,List.all_append,h,g]
  rfl

lemma joinSame {xs ys : List α} {i n m : Nat}
    (h : same xs ys i n) (g : same xs ys (i+n) m) : same xs ys i (n+m) := by
  unfold same at *
  rw [List.take_add, List.take_add (l := ys.drop i),List.drop_drop,List.drop_drop,h,g]

lemma finishEvery {xs : List α} {p : α → Bool} {n : Nat}
    (h : every xs p 0 n) (l : xs.length ≤ n) : xs.all p = true := by
  simpa only [every,List.drop_zero,List.take_of_length_le l] using h

lemma finishSame [BEq α] [LawfulBEq α] {xs ys : List α} {n : Nat}
    (h : same xs ys 0 n) (l : xs.length ≤ n) (r : ys.length ≤ n) : (xs == ys) = true := by
  apply beq_iff_eq.mpr
  simpa only [same,List.drop_zero,List.take_of_length_le l,List.take_of_length_le r] using h

end Av1324C30aLB.Chunks
