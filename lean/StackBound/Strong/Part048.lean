module

public import StackBound.Strong.Data
public import StackBound.Strong.Part044
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row192 : checkRows check 192 1 := by
  unfold checkRows
  decide +kernel
theorem row193 : checkRows check 193 1 := by
  unfold checkRows
  decide +kernel
theorem row194 : checkRows check 194 1 := by
  unfold checkRows
  decide +kernel
theorem row195 : checkRows check 195 1 := by
  unfold checkRows
  decide +kernel

theorem chunk48 : checkRows check 192 4 :=
  (@join check 192 2 2 (@join check 192 1 1 row192
  row193)
  (@join check 194 1 1 row194
  row195))

end StackBound.Strong
