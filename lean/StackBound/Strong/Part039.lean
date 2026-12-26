module

public import StackBound.Strong.Data
public import StackBound.Strong.Part035
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row156 : checkRows check 156 1 := by
  unfold checkRows
  decide +kernel
theorem row157 : checkRows check 157 1 := by
  unfold checkRows
  decide +kernel
theorem row158 : checkRows check 158 1 := by
  unfold checkRows
  decide +kernel
theorem row159 : checkRows check 159 1 := by
  unfold checkRows
  decide +kernel

theorem chunk39 : checkRows check 156 4 :=
  (@join check 156 2 2 (@join check 156 1 1 row156
  row157)
  (@join check 158 1 1 row158
  row159))

end StackBound.Strong
