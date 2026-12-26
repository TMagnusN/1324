module

public import StackBound.Strong.Data
public import StackBound.Strong.Part077
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row324 : checkRows check 324 1 := by
  unfold checkRows
  decide +kernel
theorem row325 : checkRows check 325 1 := by
  unfold checkRows
  decide +kernel
theorem row326 : checkRows check 326 1 := by
  unfold checkRows
  decide +kernel
theorem row327 : checkRows check 327 1 := by
  unfold checkRows
  decide +kernel

theorem chunk81 : checkRows check 324 4 :=
  (@join check 324 2 2 (@join check 324 1 1 row324
  row325)
  (@join check 326 1 1 row326
  row327))

end StackBound.Strong
