module

public import StackBound.Strong.Data
public import StackBound.Strong.Part084
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row352 : checkRows check 352 1 := by
  unfold checkRows
  decide +kernel
theorem row353 : checkRows check 353 1 := by
  unfold checkRows
  decide +kernel
theorem row354 : checkRows check 354 1 := by
  unfold checkRows
  decide +kernel
theorem row355 : checkRows check 355 1 := by
  unfold checkRows
  decide +kernel

theorem chunk88 : checkRows check 352 4 :=
  (@join check 352 2 2 (@join check 352 1 1 row352
  row353)
  (@join check 354 1 1 row354
  row355))

end StackBound.Strong
