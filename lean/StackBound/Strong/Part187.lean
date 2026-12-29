module

public import StackBound.Strong.Data
public import StackBound.Strong.Part183
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row748 : checkRows check 748 1 := by
  unfold checkRows
  decide +kernel
theorem row749 : checkRows check 749 1 := by
  unfold checkRows
  decide +kernel
theorem row750 : checkRows check 750 1 := by
  unfold checkRows
  decide +kernel
theorem row751 : checkRows check 751 1 := by
  unfold checkRows
  decide +kernel

theorem chunk187 : checkRows check 748 4 :=
  (@join check 748 2 2 (@join check 748 1 1 row748
  row749)
  (@join check 750 1 1 row750
  row751))

end StackBound.Strong
