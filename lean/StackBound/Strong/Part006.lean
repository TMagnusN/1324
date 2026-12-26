module

public import StackBound.Strong.Data
public import StackBound.Strong.Part002
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row24 : checkRows check 24 1 := by
  unfold checkRows
  decide +kernel
theorem row25 : checkRows check 25 1 := by
  unfold checkRows
  decide +kernel
theorem row26 : checkRows check 26 1 := by
  unfold checkRows
  decide +kernel
theorem row27 : checkRows check 27 1 := by
  unfold checkRows
  decide +kernel

theorem chunk6 : checkRows check 24 4 :=
  (@join check 24 2 2 (@join check 24 1 1 row24
  row25)
  (@join check 26 1 1 row26
  row27))

end StackBound.Strong
