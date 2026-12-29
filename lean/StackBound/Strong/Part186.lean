module

public import StackBound.Strong.Data
public import StackBound.Strong.Part182
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row744 : checkRows check 744 1 := by
  unfold checkRows
  decide +kernel
theorem row745 : checkRows check 745 1 := by
  unfold checkRows
  decide +kernel
theorem row746 : checkRows check 746 1 := by
  unfold checkRows
  decide +kernel
theorem row747 : checkRows check 747 1 := by
  unfold checkRows
  decide +kernel

theorem chunk186 : checkRows check 744 4 :=
  (@join check 744 2 2 (@join check 744 1 1 row744
  row745)
  (@join check 746 1 1 row746
  row747))

end StackBound.Strong
