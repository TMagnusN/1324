module

public import StackBound.Strong.Data
public import StackBound.Strong.Part067
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row284 : checkRows check 284 1 := by
  unfold checkRows
  decide +kernel
theorem row285 : checkRows check 285 1 := by
  unfold checkRows
  decide +kernel
theorem row286 : checkRows check 286 1 := by
  unfold checkRows
  decide +kernel
theorem row287 : checkRows check 287 1 := by
  unfold checkRows
  decide +kernel

theorem chunk71 : checkRows check 284 4 :=
  (@join check 284 2 2 (@join check 284 1 1 row284
  row285)
  (@join check 286 1 1 row286
  row287))

end StackBound.Strong
