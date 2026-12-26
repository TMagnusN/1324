module

public import StackBound.Strong.Data
public import StackBound.Strong.Part053
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row228 : checkRows check 228 1 := by
  unfold checkRows
  decide +kernel
theorem row229 : checkRows check 229 1 := by
  unfold checkRows
  decide +kernel
theorem row230 : checkRows check 230 1 := by
  unfold checkRows
  decide +kernel
theorem row231 : checkRows check 231 1 := by
  unfold checkRows
  decide +kernel

theorem chunk57 : checkRows check 228 4 :=
  (@join check 228 2 2 (@join check 228 1 1 row228
  row229)
  (@join check 230 1 1 row230
  row231))

end StackBound.Strong
