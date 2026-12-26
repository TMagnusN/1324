module

public import StackBound.Strong.Data
public import StackBound.Strong.Part055
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row236 : checkRows check 236 1 := by
  unfold checkRows
  decide +kernel
theorem row237 : checkRows check 237 1 := by
  unfold checkRows
  decide +kernel
theorem row238 : checkRows check 238 1 := by
  unfold checkRows
  decide +kernel
theorem row239 : checkRows check 239 1 := by
  unfold checkRows
  decide +kernel

theorem chunk59 : checkRows check 236 4 :=
  (@join check 236 2 2 (@join check 236 1 1 row236
  row237)
  (@join check 238 1 1 row238
  row239))

end StackBound.Strong
