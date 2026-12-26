module

public import StackBound.SparseCore

@[expose] public section

namespace StackBound
abbrev Blocks := Bool → Nat → Nat → Nat

structure Packing where
  base : Nat
  bound : Nat
  data : Blocks

namespace Packing

def digit (B j x : Nat) := x / B^j % B

def vector (P : Packing) : Potential :=
  fun s i j => digit P.base j (P.data true s i)

def mix (M : Machine) (E : Routes) (F : Blocks) (b : Bool) (s i : Nat) :=
  Machine.gather (fun e =>
    let t := M.move b s e.1
    if t < M.states then M.coeff e.1 * F b t e.2 else 0) (E b i)

def indices (M : Machine) (E : Routes) (b : Bool) : Bool :=
  (List.range (M.size b)).all fun i => (E b i).all fun e => decide (e.2 < M.size b)

def small (M : Machine) (E : Routes) (P : Packing) (b : Bool) : Bool :=
  (List.range (M.size b)).all fun i =>
    decide (Machine.gather (fun e => M.coeff e.1) (E b i) * P.bound < P.base)

def line (M : Machine) (E : Routes) (P : Packing) (num div s i j : Nat) : Bool :=
  let v := P.vector s i j
  let A := div * digit P.base j (mix M E P.data true s i)
  let B := div * digit P.base i (mix M E P.data false s j)
  let W := num * M.den * v
  decide (v = digit P.base i (P.data false s j)) &&
  decide (v < P.bound) && decide (0 < v) &&
  decide (A+B < W) && decide (4*A*B < (W-(A+B))^2)

def test (M : Machine) (E : Routes) (P : Packing) (num div s : Nat) : Bool :=
  (List.range (M.size true)).all fun i =>
    (List.range (M.size false)).all fun j => line M E P num div s i j

def config (M : Machine) (E : Routes) (P : Packing) : Bool :=
  decide (0 < P.base) && decide (0 < P.bound) &&
    M.routed E true && M.routed E false && indices M E true && indices M E false &&
    small M E P true && small M E P false

end Packing
end StackBound
