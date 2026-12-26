module

public import StackBound.Strong.Data
public import StackBound.Strong.Part085
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row356 : checkRows check 356 1 := by
  unfold checkRows
  decide +kernel
theorem row357 : checkRows check 357 1 := by
  unfold checkRows
  decide +kernel
theorem row358 : checkRows check 358 1 := by
  unfold checkRows
  decide +kernel
theorem row359 : checkRows check 359 1 := by
  unfold checkRows
  decide +kernel

theorem chunk89 : checkRows check 356 4 :=
  (@join check 356 2 2 (@join check 356 1 1 row356
  row357)
  (@join check 358 1 1 row358
  row359))

end StackBound.Strong
