module

public import StackBound.Strong.Data
public import StackBound.Strong.Part186
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row760 : checkRows check 760 1 := by
  unfold checkRows
  decide +kernel
theorem row761 : checkRows check 761 1 := by
  unfold checkRows
  decide +kernel
theorem row762 : checkRows check 762 1 := by
  unfold checkRows
  decide +kernel
theorem row763 : checkRows check 763 1 := by
  unfold checkRows
  decide +kernel

theorem chunk190 : checkRows check 760 4 :=
  (@join check 760 2 2 (@join check 760 1 1 row760
  row761)
  (@join check 762 1 1 row762
  row763))

end StackBound.Strong
