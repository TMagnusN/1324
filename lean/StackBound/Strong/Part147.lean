module

public import StackBound.Strong.Data
public import StackBound.Strong.Part143
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row588 : checkRows check 588 1 := by
  unfold checkRows
  decide +kernel
theorem row589 : checkRows check 589 1 := by
  unfold checkRows
  decide +kernel
theorem row590 : checkRows check 590 1 := by
  unfold checkRows
  decide +kernel
theorem row591 : checkRows check 591 1 := by
  unfold checkRows
  decide +kernel

theorem chunk147 : checkRows check 588 4 :=
  (@join check 588 2 2 (@join check 588 1 1 row588
  row589)
  (@join check 590 1 1 row590
  row591))

end StackBound.Strong
