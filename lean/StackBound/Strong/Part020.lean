module

public import StackBound.Strong.Data
public import StackBound.Strong.Part016
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row80 : checkRows check 80 1 := by
  unfold checkRows
  decide +kernel
theorem row81 : checkRows check 81 1 := by
  unfold checkRows
  decide +kernel
theorem row82 : checkRows check 82 1 := by
  unfold checkRows
  decide +kernel
theorem row83 : checkRows check 83 1 := by
  unfold checkRows
  decide +kernel

theorem chunk20 : checkRows check 80 4 :=
  (@join check 80 2 2 (@join check 80 1 1 row80
  row81)
  (@join check 82 1 1 row82
  row83))

end StackBound.Strong
