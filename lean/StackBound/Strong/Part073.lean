module

public import StackBound.Strong.Data
public import StackBound.Strong.Part069
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row292 : checkRows check 292 1 := by
  unfold checkRows
  decide +kernel
theorem row293 : checkRows check 293 1 := by
  unfold checkRows
  decide +kernel
theorem row294 : checkRows check 294 1 := by
  unfold checkRows
  decide +kernel
theorem row295 : checkRows check 295 1 := by
  unfold checkRows
  decide +kernel

theorem chunk73 : checkRows check 292 4 :=
  (@join check 292 2 2 (@join check 292 1 1 row292
  row293)
  (@join check 294 1 1 row294
  row295))

end StackBound.Strong
