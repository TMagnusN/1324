module

public import StackBound.Strong.Data
public import StackBound.Strong.Part149
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row612 : checkRows check 612 1 := by
  unfold checkRows
  decide +kernel
theorem row613 : checkRows check 613 1 := by
  unfold checkRows
  decide +kernel
theorem row614 : checkRows check 614 1 := by
  unfold checkRows
  decide +kernel
theorem row615 : checkRows check 615 1 := by
  unfold checkRows
  decide +kernel

theorem chunk153 : checkRows check 612 4 :=
  (@join check 612 2 2 (@join check 612 1 1 row612
  row613)
  (@join check 614 1 1 row614
  row615))

end StackBound.Strong
