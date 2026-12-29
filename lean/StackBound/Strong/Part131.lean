module

public import StackBound.Strong.Data
public import StackBound.Strong.Part127
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row524 : checkRows check 524 1 := by
  unfold checkRows
  decide +kernel
theorem row525 : checkRows check 525 1 := by
  unfold checkRows
  decide +kernel
theorem row526 : checkRows check 526 1 := by
  unfold checkRows
  decide +kernel
theorem row527 : checkRows check 527 1 := by
  unfold checkRows
  decide +kernel

theorem chunk131 : checkRows check 524 4 :=
  (@join check 524 2 2 (@join check 524 1 1 row524
  row525)
  (@join check 526 1 1 row526
  row527))

end StackBound.Strong
