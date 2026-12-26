module

public import StackBound.Strong.Data
public import StackBound.Strong.Part063
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row268 : checkRows check 268 1 := by
  unfold checkRows
  decide +kernel
theorem row269 : checkRows check 269 1 := by
  unfold checkRows
  decide +kernel
theorem row270 : checkRows check 270 1 := by
  unfold checkRows
  decide +kernel
theorem row271 : checkRows check 271 1 := by
  unfold checkRows
  decide +kernel

theorem chunk67 : checkRows check 268 4 :=
  (@join check 268 2 2 (@join check 268 1 1 row268
  row269)
  (@join check 270 1 1 row270
  row271))

end StackBound.Strong
