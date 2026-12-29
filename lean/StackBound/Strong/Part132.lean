module

public import StackBound.Strong.Data
public import StackBound.Strong.Part128
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row528 : checkRows check 528 1 := by
  unfold checkRows
  decide +kernel
theorem row529 : checkRows check 529 1 := by
  unfold checkRows
  decide +kernel
theorem row530 : checkRows check 530 1 := by
  unfold checkRows
  decide +kernel
theorem row531 : checkRows check 531 1 := by
  unfold checkRows
  decide +kernel

theorem chunk132 : checkRows check 528 4 :=
  (@join check 528 2 2 (@join check 528 1 1 row528
  row529)
  (@join check 530 1 1 row530
  row531))

end StackBound.Strong
