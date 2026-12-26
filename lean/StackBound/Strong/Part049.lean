module

public import StackBound.Strong.Data
public import StackBound.Strong.Part045
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row196 : checkRows check 196 1 := by
  unfold checkRows
  decide +kernel
theorem row197 : checkRows check 197 1 := by
  unfold checkRows
  decide +kernel
theorem row198 : checkRows check 198 1 := by
  unfold checkRows
  decide +kernel
theorem row199 : checkRows check 199 1 := by
  unfold checkRows
  decide +kernel

theorem chunk49 : checkRows check 196 4 :=
  (@join check 196 2 2 (@join check 196 1 1 row196
  row197)
  (@join check 198 1 1 row198
  row199))

end StackBound.Strong
