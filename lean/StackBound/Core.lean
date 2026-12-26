module

@[expose] public section

/- Finite data only. The checkers in this file use Lean's core library. -/
namespace StackBound

/-- States 0,...,states-1 are live. A move outside this interval rejects. -/
structure Machine where
  cap : Nat
  states : Nat
  size : Bool → Nat
  move : Bool → Nat → Nat → Nat
  push : Bool → Nat → Nat → Nat
  view : Nat → List (Nat × Nat)

namespace Machine

def step (M : Machine) (blue : Bool) (s d : Nat) : Nat := M.move blue s (min d M.cap)
def cons (M : Machine) (blue : Bool) (d i : Nat) : Nat := M.push blue (min d M.cap) i

def code (M : Machine) (blue : Bool) : List Nat → Nat
  | [] => 0
  | d :: u => M.cons blue d (M.code blue u)

/-- A pair (b,r) in the view requires a cut with at least b outstanding
blue children and at most r free red roots. -/
def blueOK (M : Machine) (s d : Nat) : Bool :=
  let t := M.move true s d
  decide (t < M.states) &&
    (M.view t).all fun w =>
      decide (w.1 ≤ d) ||
        (M.view s).any fun u => decide (w.1 + 1 ≤ u.1 + d ∧ u.2 ≤ w.2)

def redOK (M : Machine) (s d : Nat) : Bool :=
  let t := M.move false s d
  if t < M.states then
    (M.view t).all fun w =>
      (M.view s).any fun u => decide (0 < u.1 ∧ w.1 ≤ u.1 ∧ u.2 + 1 ≤ w.2 + d)
  else
    (M.view s).any fun u => decide (0 < u.1 ∧ u.2 < d)

def codeOK (M : Machine) (b : Bool) : Bool :=
  decide (0 < M.size b) &&
    (List.range (M.cap+1)).all fun d =>
      (List.range (M.size b)).all fun i => decide (M.push b d i < M.size b)

def valid (M : Machine) : Bool :=
  decide (0 < M.states) && decide (M.view 0 = []) && M.codeOK true && M.codeOK false &&
    (List.range M.states).all fun s =>
      (List.range (M.cap+1)).all fun d => M.blueOK s d && M.redOK s d

end Machine
end StackBound


namespace StackBound

def accum : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => accum n f + f n

abbrev Potential := Nat → Nat → Nat → Nat

namespace Machine

def den (M : Machine) := 2 * 3^M.cap

def coeff (M : Machine) (d : Nat) :=
  if d < M.cap then 3 * 2^d * 3^(M.cap-d) else 9 * 2^M.cap

def part (M : Machine) (p : Potential) (b : Bool) (s i j d : Nat) : Nat :=
  let t := M.move b s d
  if t < M.states then
    accum (M.size b) fun k =>
      if M.push b d k = (if b then i else j) then
        if b then p t k j else p t i k
      else 0
  else 0

def total (M : Machine) (p : Potential) (b : Bool) (s i j : Nat) : Nat :=
  accum (M.cap+1) fun d => M.coeff d * M.part p b s i j d

def row (M : Machine) (p : Potential) (num div s i j : Nat) : Bool :=
  let v := p s i j
  let A := div * M.total p true s i j
  let B := div * M.total p false s i j
  let W := num * M.den * v
  decide (0 < v) && decide (A+B < W) && decide (4*A*B < (W-(A+B))^2)

def checkState (M : Machine) (p : Potential) (num div s : Nat) : Bool :=
  (List.range (M.size true)).all fun i =>
    (List.range (M.size false)).all fun j => M.row p num div s i j

end Machine
end StackBound

