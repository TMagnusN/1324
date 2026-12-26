module

public import StackBound.Strong.Data
public import StackBound.Strong.Part062
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row264 : checkRows check 264 1 := by
  unfold checkRows
  decide +kernel
theorem row265 : checkRows check 265 1 := by
  unfold checkRows
  decide +kernel
theorem row266 : checkRows check 266 1 := by
  unfold checkRows
  decide +kernel
theorem row267 : checkRows check 267 1 := by
  unfold checkRows
  decide +kernel

theorem chunk66 : checkRows check 264 4 :=
  (@join check 264 2 2 (@join check 264 1 1 row264
  row265)
  (@join check 266 1 1 row266
  row267))

end StackBound.Strong
