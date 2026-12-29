module

public import StackBound.Strong.Data
public import StackBound.Strong.Part163
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row668 : checkRows check 668 1 := by
  unfold checkRows
  decide +kernel
theorem row669 : checkRows check 669 1 := by
  unfold checkRows
  decide +kernel
theorem row670 : checkRows check 670 1 := by
  unfold checkRows
  decide +kernel
theorem row671 : checkRows check 671 1 := by
  unfold checkRows
  decide +kernel

theorem chunk167 : checkRows check 668 4 :=
  (@join check 668 2 2 (@join check 668 1 1 row668
  row669)
  (@join check 670 1 1 row670
  row671))

end StackBound.Strong
