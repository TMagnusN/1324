module

public import StackBound.Strong.Data
public import StackBound.Strong.Part120
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row496 : checkRows check 496 1 := by
  unfold checkRows
  decide +kernel
theorem row497 : checkRows check 497 1 := by
  unfold checkRows
  decide +kernel
theorem row498 : checkRows check 498 1 := by
  unfold checkRows
  decide +kernel
theorem row499 : checkRows check 499 1 := by
  unfold checkRows
  decide +kernel

theorem chunk124 : checkRows check 496 4 :=
  (@join check 496 2 2 (@join check 496 1 1 row496
  row497)
  (@join check 498 1 1 row498
  row499))

end StackBound.Strong
