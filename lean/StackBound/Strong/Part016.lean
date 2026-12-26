module

public import StackBound.Strong.Data
public import StackBound.Strong.Part012
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row64 : checkRows check 64 1 := by
  unfold checkRows
  decide +kernel
theorem row65 : checkRows check 65 1 := by
  unfold checkRows
  decide +kernel
theorem row66 : checkRows check 66 1 := by
  unfold checkRows
  decide +kernel
theorem row67 : checkRows check 67 1 := by
  unfold checkRows
  decide +kernel

theorem chunk16 : checkRows check 64 4 :=
  (@join check 64 2 2 (@join check 64 1 1 row64
  row65)
  (@join check 66 1 1 row66
  row67))

end StackBound.Strong
