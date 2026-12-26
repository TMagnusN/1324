module

public import StackBound.Strong.Data
public import StackBound.Strong.Part086
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row360 : checkRows check 360 1 := by
  unfold checkRows
  decide +kernel
theorem row361 : checkRows check 361 1 := by
  unfold checkRows
  decide +kernel
theorem row362 : checkRows check 362 1 := by
  unfold checkRows
  decide +kernel
theorem row363 : checkRows check 363 1 := by
  unfold checkRows
  decide +kernel

theorem chunk90 : checkRows check 360 4 :=
  (@join check 360 2 2 (@join check 360 1 1 row360
  row361)
  (@join check 362 1 1 row362
  row363))

end StackBound.Strong
