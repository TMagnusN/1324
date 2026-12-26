module

public import StackBound.Strong.Data
public import StackBound.Strong.Part043
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row188 : checkRows check 188 1 := by
  unfold checkRows
  decide +kernel
theorem row189 : checkRows check 189 1 := by
  unfold checkRows
  decide +kernel
theorem row190 : checkRows check 190 1 := by
  unfold checkRows
  decide +kernel
theorem row191 : checkRows check 191 1 := by
  unfold checkRows
  decide +kernel

theorem chunk47 : checkRows check 188 4 :=
  (@join check 188 2 2 (@join check 188 1 1 row188
  row189)
  (@join check 190 1 1 row190
  row191))

end StackBound.Strong
