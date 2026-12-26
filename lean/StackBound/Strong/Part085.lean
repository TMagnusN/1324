module

public import StackBound.Strong.Data
public import StackBound.Strong.Part081
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row340 : checkRows check 340 1 := by
  unfold checkRows
  decide +kernel
theorem row341 : checkRows check 341 1 := by
  unfold checkRows
  decide +kernel
theorem row342 : checkRows check 342 1 := by
  unfold checkRows
  decide +kernel
theorem row343 : checkRows check 343 1 := by
  unfold checkRows
  decide +kernel

theorem chunk85 : checkRows check 340 4 :=
  (@join check 340 2 2 (@join check 340 1 1 row340
  row341)
  (@join check 342 1 1 row342
  row343))

end StackBound.Strong
