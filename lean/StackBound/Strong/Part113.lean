module

public import StackBound.Strong.Data
public import StackBound.Strong.Part109
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row452 : checkRows check 452 1 := by
  unfold checkRows
  decide +kernel
theorem row453 : checkRows check 453 1 := by
  unfold checkRows
  decide +kernel
theorem row454 : checkRows check 454 1 := by
  unfold checkRows
  decide +kernel
theorem row455 : checkRows check 455 1 := by
  unfold checkRows
  decide +kernel

theorem chunk113 : checkRows check 452 4 :=
  (@join check 452 2 2 (@join check 452 1 1 row452
  row453)
  (@join check 454 1 1 row454
  row455))

end StackBound.Strong
