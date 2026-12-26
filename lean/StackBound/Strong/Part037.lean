module

public import StackBound.Strong.Data
public import StackBound.Strong.Part033
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row148 : checkRows check 148 1 := by
  unfold checkRows
  decide +kernel
theorem row149 : checkRows check 149 1 := by
  unfold checkRows
  decide +kernel
theorem row150 : checkRows check 150 1 := by
  unfold checkRows
  decide +kernel
theorem row151 : checkRows check 151 1 := by
  unfold checkRows
  decide +kernel

theorem chunk37 : checkRows check 148 4 :=
  (@join check 148 2 2 (@join check 148 1 1 row148
  row149)
  (@join check 150 1 1 row150
  row151))

end StackBound.Strong
