module

public import StackBound.Strong.Data
public import StackBound.Strong.Part177
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row724 : checkRows check 724 1 := by
  unfold checkRows
  decide +kernel
theorem row725 : checkRows check 725 1 := by
  unfold checkRows
  decide +kernel
theorem row726 : checkRows check 726 1 := by
  unfold checkRows
  decide +kernel
theorem row727 : checkRows check 727 1 := by
  unfold checkRows
  decide +kernel

theorem chunk181 : checkRows check 724 4 :=
  (@join check 724 2 2 (@join check 724 1 1 row724
  row725)
  (@join check 726 1 1 row726
  row727))

end StackBound.Strong
