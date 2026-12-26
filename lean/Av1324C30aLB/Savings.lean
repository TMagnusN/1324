module
public import Av1324C30aLB.LPCheck

@[expose] public section

namespace Av1324C30aLB

/-- Join independently checked segments of the two matched tables. -/
def Saved (c : Iv) (e : Int) (y r : List Int) (g : Int) : Prop :=
  y.length = r.length ∧ smallSavingsRow c e y r = (true,g)

def stepSave (c : Iv) (e : Int) (p : Bool × Int) (z : Int × Int) : Bool × Int :=
  let delta := e - deficitHiOfY c z.1
  (p.1 && deficitOkY c z.1 && (0 ≤ z.2) && (0 ≤ delta),
   p.2 + fdiv (z.2 * delta) S_INT)

lemma shiftSave (c : Iv) (e : Int) (l : List (Int × Int))
    (x : Bool × Int) (g : Int) :
    l.foldl (stepSave c e) (x.1,g+x.2) =
    let z := l.foldl (stepSave c e) x
    (z.1,g+z.2) := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih =>
    rw [List.foldl_cons,List.foldl_cons,← ih]
    simp [stepSave,Int.add_assoc]

lemma joinSave {c : Iv} {e : Int} {y r y' r' : List Int} {a b : Int}
    (ha : Saved c e y r a) (hb : Saved c e y' r' b) :
    Saved c e (y++y') (r++r') (a+b) := by
  obtain ⟨la,sa⟩ := ha
  obtain ⟨lb,sb⟩ := hb
  refine ⟨by simp only [List.length_append,la,lb],?_⟩
  change (y.zip r).foldl (stepSave c e) (true,0) = (true,a) at sa
  change (y'.zip r').foldl (stepSave c e) (true,0) = (true,b) at sb
  change ((y++y').zip (r++r')).foldl (stepSave c e) (true,0) = _
  rw [List.zip_append la,List.foldl_append,sa]
  have h := shiftSave c e (y'.zip r') (true,0) a
  rw [sb] at h
  simpa only [Int.add_zero] using h

lemma of_saved {c : Iv} {weights : List Int} {lamTab ys rs : List (List Int)} {m : Nat}
    {v : Int}
    (h : Saved c (envSupLo weights lamTab m) (ys.getD m []) (rs.getD m []) v) :
    smallSavingsRowEntry c weights lamTab ys rs m = (true,v) := by
  simp only [smallSavingsRowEntry,h.2,h.1,beq_self_eq_true,Bool.and_true]

end Av1324C30aLB
