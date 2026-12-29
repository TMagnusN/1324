module

public import StackBound.Strong.Data
public import StackBound.Strong.Part114
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row472 : checkRows check 472 1 := by
  unfold checkRows
  decide +kernel
theorem row473 : checkRows check 473 1 := by
  unfold checkRows
  decide +kernel
theorem row474 : checkRows check 474 1 := by
  unfold checkRows
  decide +kernel
theorem row475 : checkRows check 475 1 := by
  unfold checkRows
  decide +kernel

theorem chunk118 : checkRows check 472 4 :=
  (@join check 472 2 2 (@join check 472 1 1 row472
  row473)
  (@join check 474 1 1 row474
  row475))

end StackBound.Strong
