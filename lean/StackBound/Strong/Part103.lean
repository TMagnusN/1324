module

public import StackBound.Strong.Data
public import StackBound.Strong.Part099
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row412 : checkRows check 412 1 := by
  unfold checkRows
  decide +kernel
theorem row413 : checkRows check 413 1 := by
  unfold checkRows
  decide +kernel
theorem row414 : checkRows check 414 1 := by
  unfold checkRows
  decide +kernel
theorem row415 : checkRows check 415 1 := by
  unfold checkRows
  decide +kernel

theorem chunk103 : checkRows check 412 4 :=
  (@join check 412 2 2 (@join check 412 1 1 row412
  row413)
  (@join check 414 1 1 row414
  row415))

end StackBound.Strong
