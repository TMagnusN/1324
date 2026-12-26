module

public import StackBound.Strong.Data
public import StackBound.Strong.Part049
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row212 : checkRows check 212 1 := by
  unfold checkRows
  decide +kernel
theorem row213 : checkRows check 213 1 := by
  unfold checkRows
  decide +kernel
theorem row214 : checkRows check 214 1 := by
  unfold checkRows
  decide +kernel
theorem row215 : checkRows check 215 1 := by
  unfold checkRows
  decide +kernel

theorem chunk53 : checkRows check 212 4 :=
  (@join check 212 2 2 (@join check 212 1 1 row212
  row213)
  (@join check 214 1 1 row214
  row215))

end StackBound.Strong
