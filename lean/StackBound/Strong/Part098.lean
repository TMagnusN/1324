module

public import StackBound.Strong.Data
public import StackBound.Strong.Part094
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row392 : checkRows check 392 1 := by
  unfold checkRows
  decide +kernel
theorem row393 : checkRows check 393 1 := by
  unfold checkRows
  decide +kernel
theorem row394 : checkRows check 394 1 := by
  unfold checkRows
  decide +kernel
theorem row395 : checkRows check 395 1 := by
  unfold checkRows
  decide +kernel

theorem chunk98 : checkRows check 392 4 :=
  (@join check 392 2 2 (@join check 392 1 1 row392
  row393)
  (@join check 394 1 1 row394
  row395))

end StackBound.Strong
