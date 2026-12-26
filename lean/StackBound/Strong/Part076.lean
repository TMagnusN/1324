module

public import StackBound.Strong.Data
public import StackBound.Strong.Part072
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row304 : checkRows check 304 1 := by
  unfold checkRows
  decide +kernel
theorem row305 : checkRows check 305 1 := by
  unfold checkRows
  decide +kernel
theorem row306 : checkRows check 306 1 := by
  unfold checkRows
  decide +kernel
theorem row307 : checkRows check 307 1 := by
  unfold checkRows
  decide +kernel

theorem chunk76 : checkRows check 304 4 :=
  (@join check 304 2 2 (@join check 304 1 1 row304
  row305)
  (@join check 306 1 1 row306
  row307))

end StackBound.Strong
