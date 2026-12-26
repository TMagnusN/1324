module

public import StackBound.Strong.Data
public import StackBound.Strong.Part003
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row28 : checkRows check 28 1 := by
  unfold checkRows
  decide +kernel
theorem row29 : checkRows check 29 1 := by
  unfold checkRows
  decide +kernel
theorem row30 : checkRows check 30 1 := by
  unfold checkRows
  decide +kernel
theorem row31 : checkRows check 31 1 := by
  unfold checkRows
  decide +kernel

theorem chunk7 : checkRows check 28 4 :=
  (@join check 28 2 2 (@join check 28 1 1 row28
  row29)
  (@join check 30 1 1 row30
  row31))

end StackBound.Strong
