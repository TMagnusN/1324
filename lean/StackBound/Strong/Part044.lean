module

public import StackBound.Strong.Data
public import StackBound.Strong.Part040
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row176 : checkRows check 176 1 := by
  unfold checkRows
  decide +kernel
theorem row177 : checkRows check 177 1 := by
  unfold checkRows
  decide +kernel
theorem row178 : checkRows check 178 1 := by
  unfold checkRows
  decide +kernel
theorem row179 : checkRows check 179 1 := by
  unfold checkRows
  decide +kernel

theorem chunk44 : checkRows check 176 4 :=
  (@join check 176 2 2 (@join check 176 1 1 row176
  row177)
  (@join check 178 1 1 row178
  row179))

end StackBound.Strong
