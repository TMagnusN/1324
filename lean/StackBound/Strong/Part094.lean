module

public import StackBound.Strong.Data
public import StackBound.Strong.Part090
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row376 : checkRows check 376 1 := by
  unfold checkRows
  decide +kernel
theorem row377 : checkRows check 377 1 := by
  unfold checkRows
  decide +kernel
theorem row378 : checkRows check 378 1 := by
  unfold checkRows
  decide +kernel
theorem row379 : checkRows check 379 1 := by
  unfold checkRows
  decide +kernel

theorem chunk94 : checkRows check 376 4 :=
  (@join check 376 2 2 (@join check 376 1 1 row376
  row377)
  (@join check 378 1 1 row378
  row379))

end StackBound.Strong
