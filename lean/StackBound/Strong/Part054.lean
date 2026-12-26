module

public import StackBound.Strong.Data
public import StackBound.Strong.Part050
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row216 : checkRows check 216 1 := by
  unfold checkRows
  decide +kernel
theorem row217 : checkRows check 217 1 := by
  unfold checkRows
  decide +kernel
theorem row218 : checkRows check 218 1 := by
  unfold checkRows
  decide +kernel
theorem row219 : checkRows check 219 1 := by
  unfold checkRows
  decide +kernel

theorem chunk54 : checkRows check 216 4 :=
  (@join check 216 2 2 (@join check 216 1 1 row216
  row217)
  (@join check 218 1 1 row218
  row219))

end StackBound.Strong
