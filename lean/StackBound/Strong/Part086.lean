module

public import StackBound.Strong.Data
public import StackBound.Strong.Part082
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row344 : checkRows check 344 1 := by
  unfold checkRows
  decide +kernel
theorem row345 : checkRows check 345 1 := by
  unfold checkRows
  decide +kernel
theorem row346 : checkRows check 346 1 := by
  unfold checkRows
  decide +kernel
theorem row347 : checkRows check 347 1 := by
  unfold checkRows
  decide +kernel

theorem chunk86 : checkRows check 344 4 :=
  (@join check 344 2 2 (@join check 344 1 1 row344
  row345)
  (@join check 346 1 1 row346
  row347))

end StackBound.Strong
