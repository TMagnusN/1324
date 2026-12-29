module

public import StackBound.Strong.Data
public import StackBound.Strong.Part137
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row564 : checkRows check 564 1 := by
  unfold checkRows
  decide +kernel
theorem row565 : checkRows check 565 1 := by
  unfold checkRows
  decide +kernel
theorem row566 : checkRows check 566 1 := by
  unfold checkRows
  decide +kernel
theorem row567 : checkRows check 567 1 := by
  unfold checkRows
  decide +kernel

theorem chunk141 : checkRows check 564 4 :=
  (@join check 564 2 2 (@join check 564 1 1 row564
  row565)
  (@join check 566 1 1 row566
  row567))

end StackBound.Strong
