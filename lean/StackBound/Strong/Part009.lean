module

public import StackBound.Strong.Data
public import StackBound.Strong.Part005
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row36 : checkRows check 36 1 := by
  unfold checkRows
  decide +kernel
theorem row37 : checkRows check 37 1 := by
  unfold checkRows
  decide +kernel
theorem row38 : checkRows check 38 1 := by
  unfold checkRows
  decide +kernel
theorem row39 : checkRows check 39 1 := by
  unfold checkRows
  decide +kernel

theorem chunk9 : checkRows check 36 4 :=
  (@join check 36 2 2 (@join check 36 1 1 row36
  row37)
  (@join check 38 1 1 row38
  row39))

end StackBound.Strong
