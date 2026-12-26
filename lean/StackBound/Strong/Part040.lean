module

public import StackBound.Strong.Data
public import StackBound.Strong.Part036
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row160 : checkRows check 160 1 := by
  unfold checkRows
  decide +kernel
theorem row161 : checkRows check 161 1 := by
  unfold checkRows
  decide +kernel
theorem row162 : checkRows check 162 1 := by
  unfold checkRows
  decide +kernel
theorem row163 : checkRows check 163 1 := by
  unfold checkRows
  decide +kernel

theorem chunk40 : checkRows check 160 4 :=
  (@join check 160 2 2 (@join check 160 1 1 row160
  row161)
  (@join check 162 1 1 row162
  row163))

end StackBound.Strong
