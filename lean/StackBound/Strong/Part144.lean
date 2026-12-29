module

public import StackBound.Strong.Data
public import StackBound.Strong.Part140
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row576 : checkRows check 576 1 := by
  unfold checkRows
  decide +kernel
theorem row577 : checkRows check 577 1 := by
  unfold checkRows
  decide +kernel
theorem row578 : checkRows check 578 1 := by
  unfold checkRows
  decide +kernel
theorem row579 : checkRows check 579 1 := by
  unfold checkRows
  decide +kernel

theorem chunk144 : checkRows check 576 4 :=
  (@join check 576 2 2 (@join check 576 1 1 row576
  row577)
  (@join check 578 1 1 row578
  row579))

end StackBound.Strong
