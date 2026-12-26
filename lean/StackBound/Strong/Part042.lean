module

public import StackBound.Strong.Data
public import StackBound.Strong.Part038
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row168 : checkRows check 168 1 := by
  unfold checkRows
  decide +kernel
theorem row169 : checkRows check 169 1 := by
  unfold checkRows
  decide +kernel
theorem row170 : checkRows check 170 1 := by
  unfold checkRows
  decide +kernel
theorem row171 : checkRows check 171 1 := by
  unfold checkRows
  decide +kernel

theorem chunk42 : checkRows check 168 4 :=
  (@join check 168 2 2 (@join check 168 1 1 row168
  row169)
  (@join check 170 1 1 row170
  row171))

end StackBound.Strong
