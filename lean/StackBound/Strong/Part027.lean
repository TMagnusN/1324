module

public import StackBound.Strong.Data
public import StackBound.Strong.Part023
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row108 : checkRows check 108 1 := by
  unfold checkRows
  decide +kernel
theorem row109 : checkRows check 109 1 := by
  unfold checkRows
  decide +kernel
theorem row110 : checkRows check 110 1 := by
  unfold checkRows
  decide +kernel
theorem row111 : checkRows check 111 1 := by
  unfold checkRows
  decide +kernel

theorem chunk27 : checkRows check 108 4 :=
  (@join check 108 2 2 (@join check 108 1 1 row108
  row109)
  (@join check 110 1 1 row110
  row111))

end StackBound.Strong
