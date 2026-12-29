module

public import StackBound.Strong.Data
public import StackBound.Strong.Part166
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row680 : checkRows check 680 1 := by
  unfold checkRows
  decide +kernel
theorem row681 : checkRows check 681 1 := by
  unfold checkRows
  decide +kernel
theorem row682 : checkRows check 682 1 := by
  unfold checkRows
  decide +kernel
theorem row683 : checkRows check 683 1 := by
  unfold checkRows
  decide +kernel

theorem chunk170 : checkRows check 680 4 :=
  (@join check 680 2 2 (@join check 680 1 1 row680
  row681)
  (@join check 682 1 1 row682
  row683))

end StackBound.Strong
