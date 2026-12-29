module

public import StackBound.Strong.Data
public import StackBound.Strong.Part095
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row396 : checkRows check 396 1 := by
  unfold checkRows
  decide +kernel
theorem row397 : checkRows check 397 1 := by
  unfold checkRows
  decide +kernel
theorem row398 : checkRows check 398 1 := by
  unfold checkRows
  decide +kernel
theorem row399 : checkRows check 399 1 := by
  unfold checkRows
  decide +kernel

theorem chunk99 : checkRows check 396 4 :=
  (@join check 396 2 2 (@join check 396 1 1 row396
  row397)
  (@join check 398 1 1 row398
  row399))

end StackBound.Strong
