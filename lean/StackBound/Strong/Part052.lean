module

public import StackBound.Strong.Data
public import StackBound.Strong.Part048
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row208 : checkRows check 208 1 := by
  unfold checkRows
  decide +kernel
theorem row209 : checkRows check 209 1 := by
  unfold checkRows
  decide +kernel
theorem row210 : checkRows check 210 1 := by
  unfold checkRows
  decide +kernel
theorem row211 : checkRows check 211 1 := by
  unfold checkRows
  decide +kernel

theorem chunk52 : checkRows check 208 4 :=
  (@join check 208 2 2 (@join check 208 1 1 row208
  row209)
  (@join check 210 1 1 row210
  row211))

end StackBound.Strong
