module

public import StackBound.Strong.Data
public import StackBound.Strong.Part065
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row276 : checkRows check 276 1 := by
  unfold checkRows
  decide +kernel
theorem row277 : checkRows check 277 1 := by
  unfold checkRows
  decide +kernel
theorem row278 : checkRows check 278 1 := by
  unfold checkRows
  decide +kernel
theorem row279 : checkRows check 279 1 := by
  unfold checkRows
  decide +kernel

theorem chunk69 : checkRows check 276 4 :=
  (@join check 276 2 2 (@join check 276 1 1 row276
  row277)
  (@join check 278 1 1 row278
  row279))

end StackBound.Strong
