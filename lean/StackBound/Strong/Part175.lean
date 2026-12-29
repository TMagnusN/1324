module

public import StackBound.Strong.Data
public import StackBound.Strong.Part171
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row700 : checkRows check 700 1 := by
  unfold checkRows
  decide +kernel
theorem row701 : checkRows check 701 1 := by
  unfold checkRows
  decide +kernel
theorem row702 : checkRows check 702 1 := by
  unfold checkRows
  decide +kernel
theorem row703 : checkRows check 703 1 := by
  unfold checkRows
  decide +kernel

theorem chunk175 : checkRows check 700 4 :=
  (@join check 700 2 2 (@join check 700 1 1 row700
  row701)
  (@join check 702 1 1 row702
  row703))

end StackBound.Strong
