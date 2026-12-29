module

public import StackBound.Strong.Data
public import StackBound.Strong.Part118
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row488 : checkRows check 488 1 := by
  unfold checkRows
  decide +kernel
theorem row489 : checkRows check 489 1 := by
  unfold checkRows
  decide +kernel
theorem row490 : checkRows check 490 1 := by
  unfold checkRows
  decide +kernel
theorem row491 : checkRows check 491 1 := by
  unfold checkRows
  decide +kernel

theorem chunk122 : checkRows check 488 4 :=
  (@join check 488 2 2 (@join check 488 1 1 row488
  row489)
  (@join check 490 1 1 row490
  row491))

end StackBound.Strong
