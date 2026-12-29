module

public import StackBound.Strong.Data
public import StackBound.Strong.Part122
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row504 : checkRows check 504 1 := by
  unfold checkRows
  decide +kernel
theorem row505 : checkRows check 505 1 := by
  unfold checkRows
  decide +kernel
theorem row506 : checkRows check 506 1 := by
  unfold checkRows
  decide +kernel
theorem row507 : checkRows check 507 1 := by
  unfold checkRows
  decide +kernel

theorem chunk126 : checkRows check 504 4 :=
  (@join check 504 2 2 (@join check 504 1 1 row504
  row505)
  (@join check 506 1 1 row506
  row507))

end StackBound.Strong
