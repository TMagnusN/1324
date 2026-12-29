module

public import StackBound.Strong.Data
public import StackBound.Strong.Part113
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row468 : checkRows check 468 1 := by
  unfold checkRows
  decide +kernel
theorem row469 : checkRows check 469 1 := by
  unfold checkRows
  decide +kernel
theorem row470 : checkRows check 470 1 := by
  unfold checkRows
  decide +kernel
theorem row471 : checkRows check 471 1 := by
  unfold checkRows
  decide +kernel

theorem chunk117 : checkRows check 468 4 :=
  (@join check 468 2 2 (@join check 468 1 1 row468
  row469)
  (@join check 470 1 1 row470
  row471))

end StackBound.Strong
