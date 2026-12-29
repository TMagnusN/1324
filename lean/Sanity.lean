module
import Solution

namespace StackBound.Sanity
open Strong

-- Controls on the actual tables. None are imported into Solution.
example : Packing.line machine routes block 12477359 1000000 0 0 0 = true := by
  decide +kernel

example : Packing.line machine routes block 124773 10000 0 0 0 = false := by
  decide +kernel

def mismatched : Packing :=
  { block with data := fun b s i => if b then block.data b s i else 0 }

example : Packing.line machine routes mismatched 12477359 1000000 0 0 0 = false := by
  decide +kernel

def emptyRoutes : Routes := fun _ _ => []
example : machine.routed emptyRoutes true = false := by decide +kernel

def bad : Machine := { machine with view := fun _ => [(1,0)] }
example : bad.valid = false := by decide +kernel

open Av1324C30aLB
example : checkSmallDeltaAndMargin cIvData (S_INT, S_INT)
    A_loData A_hiData mu_hi_intData lamLoTabData y0TableData rhoMirTableData = false := by
  unfold checkSmallDeltaAndMargin
  rw [savingsTable]
  decide +kernel
end StackBound.Sanity
