module

public import StackBound.Strong.Data
public import StackBound.Strong.Part187
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row764 : checkRows check 764 1 := by
  unfold checkRows
  decide +kernel
theorem row765 : checkRows check 765 1 := by
  unfold checkRows
  decide +kernel
theorem row766 : checkRows check 766 1 := by
  unfold checkRows
  decide +kernel
theorem row767 : checkRows check 767 1 := by
  unfold checkRows
  decide +kernel

theorem chunk191 : checkRows check 764 4 :=
  (@join check 764 2 2 (@join check 764 1 1 row764
  row765)
  (@join check 766 1 1 row766
  row767))

end StackBound.Strong
