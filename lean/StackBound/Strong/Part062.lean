module

public import StackBound.Strong.Data
public import StackBound.Strong.Part058
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row248 : checkRows check 248 1 := by
  unfold checkRows
  decide +kernel
theorem row249 : checkRows check 249 1 := by
  unfold checkRows
  decide +kernel
theorem row250 : checkRows check 250 1 := by
  unfold checkRows
  decide +kernel
theorem row251 : checkRows check 251 1 := by
  unfold checkRows
  decide +kernel

theorem chunk62 : checkRows check 248 4 :=
  (@join check 248 2 2 (@join check 248 1 1 row248
  row249)
  (@join check 250 1 1 row250
  row251))

end StackBound.Strong
