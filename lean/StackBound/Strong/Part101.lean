module

public import StackBound.Strong.Data
public import StackBound.Strong.Part097
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row404 : checkRows check 404 1 := by
  unfold checkRows
  decide +kernel
theorem row405 : checkRows check 405 1 := by
  unfold checkRows
  decide +kernel
theorem row406 : checkRows check 406 1 := by
  unfold checkRows
  decide +kernel
theorem row407 : checkRows check 407 1 := by
  unfold checkRows
  decide +kernel

theorem chunk101 : checkRows check 404 4 :=
  (@join check 404 2 2 (@join check 404 1 1 row404
  row405)
  (@join check 406 1 1 row406
  row407))

end StackBound.Strong
