module

public import StackBound.Strong.Data
public import StackBound.Strong.Part133
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row548 : checkRows check 548 1 := by
  unfold checkRows
  decide +kernel
theorem row549 : checkRows check 549 1 := by
  unfold checkRows
  decide +kernel
theorem row550 : checkRows check 550 1 := by
  unfold checkRows
  decide +kernel
theorem row551 : checkRows check 551 1 := by
  unfold checkRows
  decide +kernel

theorem chunk137 : checkRows check 548 4 :=
  (@join check 548 2 2 (@join check 548 1 1 row548
  row549)
  (@join check 550 1 1 row550
  row551))

end StackBound.Strong
