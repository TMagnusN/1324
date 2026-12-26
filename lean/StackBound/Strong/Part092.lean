module

public import StackBound.Strong.Data
public import StackBound.Strong.Part088
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row368 : checkRows check 368 1 := by
  unfold checkRows
  decide +kernel
theorem row369 : checkRows check 369 1 := by
  unfold checkRows
  decide +kernel
theorem row370 : checkRows check 370 1 := by
  unfold checkRows
  decide +kernel
theorem row371 : checkRows check 371 1 := by
  unfold checkRows
  decide +kernel

theorem chunk92 : checkRows check 368 4 :=
  (@join check 368 2 2 (@join check 368 1 1 row368
  row369)
  (@join check 370 1 1 row370
  row371))

end StackBound.Strong
