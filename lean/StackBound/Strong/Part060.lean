module

public import StackBound.Strong.Data
public import StackBound.Strong.Part056
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row240 : checkRows check 240 1 := by
  unfold checkRows
  decide +kernel
theorem row241 : checkRows check 241 1 := by
  unfold checkRows
  decide +kernel
theorem row242 : checkRows check 242 1 := by
  unfold checkRows
  decide +kernel
theorem row243 : checkRows check 243 1 := by
  unfold checkRows
  decide +kernel

theorem chunk60 : checkRows check 240 4 :=
  (@join check 240 2 2 (@join check 240 1 1 row240
  row241)
  (@join check 242 1 1 row242
  row243))

end StackBound.Strong
