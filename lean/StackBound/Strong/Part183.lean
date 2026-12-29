module

public import StackBound.Strong.Data
public import StackBound.Strong.Part179
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row732 : checkRows check 732 1 := by
  unfold checkRows
  decide +kernel
theorem row733 : checkRows check 733 1 := by
  unfold checkRows
  decide +kernel
theorem row734 : checkRows check 734 1 := by
  unfold checkRows
  decide +kernel
theorem row735 : checkRows check 735 1 := by
  unfold checkRows
  decide +kernel

theorem chunk183 : checkRows check 732 4 :=
  (@join check 732 2 2 (@join check 732 1 1 row732
  row733)
  (@join check 734 1 1 row734
  row735))

end StackBound.Strong
