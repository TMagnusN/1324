module

public import StackBound.Strong.Data
public import StackBound.Strong.Part054
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row232 : checkRows check 232 1 := by
  unfold checkRows
  decide +kernel
theorem row233 : checkRows check 233 1 := by
  unfold checkRows
  decide +kernel
theorem row234 : checkRows check 234 1 := by
  unfold checkRows
  decide +kernel
theorem row235 : checkRows check 235 1 := by
  unfold checkRows
  decide +kernel

theorem chunk58 : checkRows check 232 4 :=
  (@join check 232 2 2 (@join check 232 1 1 row232
  row233)
  (@join check 234 1 1 row234
  row235))

end StackBound.Strong
