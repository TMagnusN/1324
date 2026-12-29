module

public import StackBound.Strong.Data
public import StackBound.Strong.Part175
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row716 : checkRows check 716 1 := by
  unfold checkRows
  decide +kernel
theorem row717 : checkRows check 717 1 := by
  unfold checkRows
  decide +kernel
theorem row718 : checkRows check 718 1 := by
  unfold checkRows
  decide +kernel
theorem row719 : checkRows check 719 1 := by
  unfold checkRows
  decide +kernel

theorem chunk179 : checkRows check 716 4 :=
  (@join check 716 2 2 (@join check 716 1 1 row716
  row717)
  (@join check 718 1 1 row718
  row719))

end StackBound.Strong
