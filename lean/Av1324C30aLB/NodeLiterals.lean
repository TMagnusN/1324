module

public meta import Lean.Elab.Term

/-!
Decimal input for interval certificates. The elaborators emit only constructor
trees. All recurrence and inequality proofs are checked in the kernel.
-/

open Lean Elab Term
namespace Av1324C30aLB.Literals
meta section

private def makeList (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x out => mkApp3 (Lean.mkConst ``List.cons [0]) ty x out) (mkApp (Lean.mkConst ``List.nil [0]) ty)

private def makePair (ty x y : Expr) : Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [0,0]) ty ty x y

private def readInt (token : String) : TermElabM Expr := do
  let some v := token.toInt? | throwError "expected integer"
  match v with
  | .ofNat n => return mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => return mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)

private def tokens (s : String) : Array String :=
  ((s.splitToList Char.isWhitespace).filter (fun t => !t.isEmpty)).toArray

private def intervals (s : String) : TermElabM (Array Expr) := do
  let values ← (tokens s).mapM readInt
  unless values.size % 2 == 0 do throwError "unpaired interval endpoint"
  return (Array.range (values.size / 2)).map fun i =>
    makePair (Lean.mkConst ``Int) values[2*i]! values[2*i+1]!

private def asIv := mkApp2 (Lean.mkConst ``Prod [0,0]) (Lean.mkConst ``Int) (Lean.mkConst ``Int)

elab "ivNodes% " points:num raw:str : term => do
  let k := points.getNat
  let dual := k == 0
  let ty := if dual then `Av1324C30aLB.DualNode else `Av1324C30aLB.WLNode
  let ctor := Lean.mkConst (ty ++ `mk)
  let mut out := #[]
  for line in raw.getString.splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let a ← intervals line
    if dual then
      unless a.size ≥ 3 do throwError "missing dual fields"
      out := out.push (mkApp3 ctor a[0]! a[1]! (makeList asIv (a.extract 2 a.size)))
    else
      unless a.size ≥ 2 + k do throwError "missing point or series fields"
      out := out.push (mkApp3 ctor a[0]! (makeList asIv (a.extract 1 (k+1)))
        (makeList asIv (a.extract (k+1) a.size)))
  return makeList (Lean.mkConst ty) out

elab "forestInts% " raw:str : term => do
  return makeList (Lean.mkConst ``Int) (← (tokens raw.getString).mapM readInt)

elab "forestLocs% " raw:str : term => do
  let values := tokens raw.getString
  unless values.size % 2 == 0 do throwError "unpaired location"
  let ty := Lean.mkConst ``Nat
  let mut out := #[]
  for i in [:values.size/2] do
    let some x := values[2*i]!.toNat? | throwError "invalid page"
    let some y := values[2*i+1]!.toNat? | throwError "invalid item"
    out := out.push (makePair ty (mkRawNatLit x) (mkRawNatLit y))
  return makeList (mkApp2 (Lean.mkConst ``Prod [0,0]) ty ty) out

end
end Av1324C30aLB.Literals
