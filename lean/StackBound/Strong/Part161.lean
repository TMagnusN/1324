module

public import StackBound.Strong.Data
public import StackBound.Strong.Part157
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row644 : checkRows check 644 1 := by
  unfold checkRows
  decide +kernel
theorem row645 : checkRows check 645 1 := by
  unfold checkRows
  decide +kernel
theorem row646 : checkRows check 646 1 := by
  unfold checkRows
  decide +kernel
theorem row647 : checkRows check 647 1 := by
  unfold checkRows
  decide +kernel

theorem chunk161 : checkRows check 644 4 :=
  (@join check 644 2 2 (@join check 644 1 1 row644
  row645)
  (@join check 646 1 1 row646
  row647))

end StackBound.Strong
