module

public import StackBound.Strong.Data
public import StackBound.Strong.Part131
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row540 : checkRows check 540 1 := by
  unfold checkRows
  decide +kernel
theorem row541 : checkRows check 541 1 := by
  unfold checkRows
  decide +kernel
theorem row542 : checkRows check 542 1 := by
  unfold checkRows
  decide +kernel
theorem row543 : checkRows check 543 1 := by
  unfold checkRows
  decide +kernel

theorem chunk135 : checkRows check 540 4 :=
  (@join check 540 2 2 (@join check 540 1 1 row540
  row541)
  (@join check 542 1 1 row542
  row543))

end StackBound.Strong
