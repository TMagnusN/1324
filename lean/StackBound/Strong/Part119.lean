module

public import StackBound.Strong.Data
public import StackBound.Strong.Part115
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row476 : checkRows check 476 1 := by
  unfold checkRows
  decide +kernel
theorem row477 : checkRows check 477 1 := by
  unfold checkRows
  decide +kernel
theorem row478 : checkRows check 478 1 := by
  unfold checkRows
  decide +kernel
theorem row479 : checkRows check 479 1 := by
  unfold checkRows
  decide +kernel

theorem chunk119 : checkRows check 476 4 :=
  (@join check 476 2 2 (@join check 476 1 1 row476
  row477)
  (@join check 478 1 1 row478
  row479))

end StackBound.Strong
