module

public import StackBound.Strong.Data
public import StackBound.Strong.Part173
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row708 : checkRows check 708 1 := by
  unfold checkRows
  decide +kernel
theorem row709 : checkRows check 709 1 := by
  unfold checkRows
  decide +kernel
theorem row710 : checkRows check 710 1 := by
  unfold checkRows
  decide +kernel
theorem row711 : checkRows check 711 1 := by
  unfold checkRows
  decide +kernel

theorem chunk177 : checkRows check 708 4 :=
  (@join check 708 2 2 (@join check 708 1 1 row708
  row709)
  (@join check 710 1 1 row710
  row711))

end StackBound.Strong
