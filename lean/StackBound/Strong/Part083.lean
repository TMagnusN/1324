module

public import StackBound.Strong.Data
public import StackBound.Strong.Part079
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row332 : checkRows check 332 1 := by
  unfold checkRows
  decide +kernel
theorem row333 : checkRows check 333 1 := by
  unfold checkRows
  decide +kernel
theorem row334 : checkRows check 334 1 := by
  unfold checkRows
  decide +kernel
theorem row335 : checkRows check 335 1 := by
  unfold checkRows
  decide +kernel

theorem chunk83 : checkRows check 332 4 :=
  (@join check 332 2 2 (@join check 332 1 1 row332
  row333)
  (@join check 334 1 1 row334
  row335))

end StackBound.Strong
