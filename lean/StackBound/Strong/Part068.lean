module

public import StackBound.Strong.Data
public import StackBound.Strong.Part064
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row272 : checkRows check 272 1 := by
  unfold checkRows
  decide +kernel
theorem row273 : checkRows check 273 1 := by
  unfold checkRows
  decide +kernel
theorem row274 : checkRows check 274 1 := by
  unfold checkRows
  decide +kernel
theorem row275 : checkRows check 275 1 := by
  unfold checkRows
  decide +kernel

theorem chunk68 : checkRows check 272 4 :=
  (@join check 272 2 2 (@join check 272 1 1 row272
  row273)
  (@join check 274 1 1 row274
  row275))

end StackBound.Strong
