module

public import StackBound.Strong.Data
public import StackBound.Strong.Part061
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row260 : checkRows check 260 1 := by
  unfold checkRows
  decide +kernel
theorem row261 : checkRows check 261 1 := by
  unfold checkRows
  decide +kernel
theorem row262 : checkRows check 262 1 := by
  unfold checkRows
  decide +kernel
theorem row263 : checkRows check 263 1 := by
  unfold checkRows
  decide +kernel

theorem chunk65 : checkRows check 260 4 :=
  (@join check 260 2 2 (@join check 260 1 1 row260
  row261)
  (@join check 262 1 1 row262
  row263))

end StackBound.Strong
