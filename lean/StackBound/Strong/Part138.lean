module

public import StackBound.Strong.Data
public import StackBound.Strong.Part134
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row552 : checkRows check 552 1 := by
  unfold checkRows
  decide +kernel
theorem row553 : checkRows check 553 1 := by
  unfold checkRows
  decide +kernel
theorem row554 : checkRows check 554 1 := by
  unfold checkRows
  decide +kernel
theorem row555 : checkRows check 555 1 := by
  unfold checkRows
  decide +kernel

theorem chunk138 : checkRows check 552 4 :=
  (@join check 552 2 2 (@join check 552 1 1 row552
  row553)
  (@join check 554 1 1 row554
  row555))

end StackBound.Strong
