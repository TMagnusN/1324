module

public import StackBound.Core

@[expose] public section

namespace StackBound

abbrev Routes := Bool → Nat → List (Nat × Nat)

namespace Machine

def routed (M : Machine) (E : Routes) (b : Bool) : Bool :=
  (List.range (M.cap+1)).all fun d =>
    (List.range (M.size b)).all fun k => (E b (M.push b d k)).contains (d,k)

def contribution (M : Machine) (p : Potential) (b : Bool) (s i j : Nat) (e : Nat × Nat) :=
  let t := M.move b s e.1
  if t < M.states then M.coeff e.1 * (if b then p t e.2 j else p t i e.2)
  else 0

def gather (f : Nat × Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: es => f e + gather f es

def sparse (M : Machine) (E : Routes) (p : Potential) (b : Bool) (s i j : Nat) :=
  gather (M.contribution p b s i j) (E b (if b then i else j))

def testRow (M : Machine) (E : Routes) (p : Potential) (num div s i j : Nat) : Bool :=
  let v := p s i j
  let A := div * M.sparse E p true s i j
  let B := div * M.sparse E p false s i j
  let W := num * M.den * v
  decide (0 < v) && decide (A+B < W) && decide (4*A*B < (W-(A+B))^2)

def sparseState (M : Machine) (E : Routes) (p : Potential) (num div s : Nat) : Bool :=
  (List.range (M.size true)).all fun i =>
    (List.range (M.size false)).all fun j => M.testRow E p num div s i j

end Machine
end StackBound
