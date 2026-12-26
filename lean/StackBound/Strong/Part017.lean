module

public import StackBound.Strong.Data
public import StackBound.Strong.Part013
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row68 : checkRows check 68 1 := by
  unfold checkRows
  decide +kernel
theorem row69 : checkRows check 69 1 := by
  unfold checkRows
  decide +kernel
theorem row70 : checkRows check 70 1 := by
  unfold checkRows
  decide +kernel
theorem row71 : checkRows check 71 1 := by
  unfold checkRows
  decide +kernel

theorem chunk17 : checkRows check 68 4 :=
  (@join check 68 2 2 (@join check 68 1 1 row68
  row69)
  (@join check 70 1 1 row70
  row71))

end StackBound.Strong
