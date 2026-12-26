module

public import StackBound.Strong.Data
public import StackBound.Strong.Part051
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row220 : checkRows check 220 1 := by
  unfold checkRows
  decide +kernel
theorem row221 : checkRows check 221 1 := by
  unfold checkRows
  decide +kernel
theorem row222 : checkRows check 222 1 := by
  unfold checkRows
  decide +kernel
theorem row223 : checkRows check 223 1 := by
  unfold checkRows
  decide +kernel

theorem chunk55 : checkRows check 220 4 :=
  (@join check 220 2 2 (@join check 220 1 1 row220
  row221)
  (@join check 222 1 1 row222
  row223))

end StackBound.Strong
