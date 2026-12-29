module

public import StackBound.Strong.Data
public import StackBound.Strong.Part130
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row536 : checkRows check 536 1 := by
  unfold checkRows
  decide +kernel
theorem row537 : checkRows check 537 1 := by
  unfold checkRows
  decide +kernel
theorem row538 : checkRows check 538 1 := by
  unfold checkRows
  decide +kernel
theorem row539 : checkRows check 539 1 := by
  unfold checkRows
  decide +kernel

theorem chunk134 : checkRows check 536 4 :=
  (@join check 536 2 2 (@join check 536 1 1 row536
  row537)
  (@join check 538 1 1 row538
  row539))

end StackBound.Strong
