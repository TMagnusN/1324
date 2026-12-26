module

public import StackBound.Strong.Data
public import StackBound.Strong.Part070
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row296 : checkRows check 296 1 := by
  unfold checkRows
  decide +kernel
theorem row297 : checkRows check 297 1 := by
  unfold checkRows
  decide +kernel
theorem row298 : checkRows check 298 1 := by
  unfold checkRows
  decide +kernel
theorem row299 : checkRows check 299 1 := by
  unfold checkRows
  decide +kernel

theorem chunk74 : checkRows check 296 4 :=
  (@join check 296 2 2 (@join check 296 1 1 row296
  row297)
  (@join check 298 1 1 row298
  row299))

end StackBound.Strong
