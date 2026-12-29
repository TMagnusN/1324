module

public import StackBound.Strong.Data
public import StackBound.Strong.Part098
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row408 : checkRows check 408 1 := by
  unfold checkRows
  decide +kernel
theorem row409 : checkRows check 409 1 := by
  unfold checkRows
  decide +kernel
theorem row410 : checkRows check 410 1 := by
  unfold checkRows
  decide +kernel
theorem row411 : checkRows check 411 1 := by
  unfold checkRows
  decide +kernel

theorem chunk102 : checkRows check 408 4 :=
  (@join check 408 2 2 (@join check 408 1 1 row408
  row409)
  (@join check 410 1 1 row410
  row411))

end StackBound.Strong
