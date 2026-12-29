module

public import StackBound.Strong.Data
public import StackBound.Strong.Part121
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row500 : checkRows check 500 1 := by
  unfold checkRows
  decide +kernel
theorem row501 : checkRows check 501 1 := by
  unfold checkRows
  decide +kernel
theorem row502 : checkRows check 502 1 := by
  unfold checkRows
  decide +kernel
theorem row503 : checkRows check 503 1 := by
  unfold checkRows
  decide +kernel

theorem chunk125 : checkRows check 500 4 :=
  (@join check 500 2 2 (@join check 500 1 1 row500
  row501)
  (@join check 502 1 1 row502
  row503))

end StackBound.Strong
