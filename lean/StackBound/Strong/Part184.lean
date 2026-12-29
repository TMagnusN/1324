module

public import StackBound.Strong.Data
public import StackBound.Strong.Part180
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row736 : checkRows check 736 1 := by
  unfold checkRows
  decide +kernel
theorem row737 : checkRows check 737 1 := by
  unfold checkRows
  decide +kernel
theorem row738 : checkRows check 738 1 := by
  unfold checkRows
  decide +kernel
theorem row739 : checkRows check 739 1 := by
  unfold checkRows
  decide +kernel

theorem chunk184 : checkRows check 736 4 :=
  (@join check 736 2 2 (@join check 736 1 1 row736
  row737)
  (@join check 738 1 1 row738
  row739))

end StackBound.Strong
