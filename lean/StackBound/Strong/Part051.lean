module

public import StackBound.Strong.Data
public import StackBound.Strong.Part047
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row204 : checkRows check 204 1 := by
  unfold checkRows
  decide +kernel
theorem row205 : checkRows check 205 1 := by
  unfold checkRows
  decide +kernel
theorem row206 : checkRows check 206 1 := by
  unfold checkRows
  decide +kernel
theorem row207 : checkRows check 207 1 := by
  unfold checkRows
  decide +kernel

theorem chunk51 : checkRows check 204 4 :=
  (@join check 204 2 2 (@join check 204 1 1 row204
  row205)
  (@join check 206 1 1 row206
  row207))

end StackBound.Strong
