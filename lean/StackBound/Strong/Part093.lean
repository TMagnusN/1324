module

public import StackBound.Strong.Data
public import StackBound.Strong.Part089
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row372 : checkRows check 372 1 := by
  unfold checkRows
  decide +kernel
theorem row373 : checkRows check 373 1 := by
  unfold checkRows
  decide +kernel
theorem row374 : checkRows check 374 1 := by
  unfold checkRows
  decide +kernel
theorem row375 : checkRows check 375 1 := by
  unfold checkRows
  decide +kernel

theorem chunk93 : checkRows check 372 4 :=
  (@join check 372 2 2 (@join check 372 1 1 row372
  row373)
  (@join check 374 1 1 row374
  row375))

end StackBound.Strong
