module

public import StackBound.Strong.Data
public import StackBound.Strong.Part161
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row660 : checkRows check 660 1 := by
  unfold checkRows
  decide +kernel
theorem row661 : checkRows check 661 1 := by
  unfold checkRows
  decide +kernel
theorem row662 : checkRows check 662 1 := by
  unfold checkRows
  decide +kernel
theorem row663 : checkRows check 663 1 := by
  unfold checkRows
  decide +kernel

theorem chunk165 : checkRows check 660 4 :=
  (@join check 660 2 2 (@join check 660 1 1 row660
  row661)
  (@join check 662 1 1 row662
  row663))

end StackBound.Strong
