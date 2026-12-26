module

public import StackBound.Strong.Data
public import StackBound.Strong.Part076
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row320 : checkRows check 320 1 := by
  unfold checkRows
  decide +kernel
theorem row321 : checkRows check 321 1 := by
  unfold checkRows
  decide +kernel
theorem row322 : checkRows check 322 1 := by
  unfold checkRows
  decide +kernel
theorem row323 : checkRows check 323 1 := by
  unfold checkRows
  decide +kernel

theorem chunk80 : checkRows check 320 4 :=
  (@join check 320 2 2 (@join check 320 1 1 row320
  row321)
  (@join check 322 1 1 row322
  row323))

end StackBound.Strong
