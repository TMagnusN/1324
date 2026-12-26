module

public import StackBound.Strong.Data
public import StackBound.Strong.Part020
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row96 : checkRows check 96 1 := by
  unfold checkRows
  decide +kernel
theorem row97 : checkRows check 97 1 := by
  unfold checkRows
  decide +kernel
theorem row98 : checkRows check 98 1 := by
  unfold checkRows
  decide +kernel
theorem row99 : checkRows check 99 1 := by
  unfold checkRows
  decide +kernel

theorem chunk24 : checkRows check 96 4 :=
  (@join check 96 2 2 (@join check 96 1 1 row96
  row97)
  (@join check 98 1 1 row98
  row99))

end StackBound.Strong
