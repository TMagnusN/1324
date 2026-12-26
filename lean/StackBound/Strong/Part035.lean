module

public import StackBound.Strong.Data
public import StackBound.Strong.Part031
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row140 : checkRows check 140 1 := by
  unfold checkRows
  decide +kernel
theorem row141 : checkRows check 141 1 := by
  unfold checkRows
  decide +kernel
theorem row142 : checkRows check 142 1 := by
  unfold checkRows
  decide +kernel
theorem row143 : checkRows check 143 1 := by
  unfold checkRows
  decide +kernel

theorem chunk35 : checkRows check 140 4 :=
  (@join check 140 2 2 (@join check 140 1 1 row140
  row141)
  (@join check 142 1 1 row142
  row143))

end StackBound.Strong
