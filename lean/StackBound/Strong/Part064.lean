module

public import StackBound.Strong.Data
public import StackBound.Strong.Part060
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row256 : checkRows check 256 1 := by
  unfold checkRows
  decide +kernel
theorem row257 : checkRows check 257 1 := by
  unfold checkRows
  decide +kernel
theorem row258 : checkRows check 258 1 := by
  unfold checkRows
  decide +kernel
theorem row259 : checkRows check 259 1 := by
  unfold checkRows
  decide +kernel

theorem chunk64 : checkRows check 256 4 :=
  (@join check 256 2 2 (@join check 256 1 1 row256
  row257)
  (@join check 258 1 1 row258
  row259))

end StackBound.Strong
