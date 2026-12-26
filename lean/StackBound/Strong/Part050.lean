module

public import StackBound.Strong.Data
public import StackBound.Strong.Part046
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row200 : checkRows check 200 1 := by
  unfold checkRows
  decide +kernel
theorem row201 : checkRows check 201 1 := by
  unfold checkRows
  decide +kernel
theorem row202 : checkRows check 202 1 := by
  unfold checkRows
  decide +kernel
theorem row203 : checkRows check 203 1 := by
  unfold checkRows
  decide +kernel

theorem chunk50 : checkRows check 200 4 :=
  (@join check 200 2 2 (@join check 200 1 1 row200
  row201)
  (@join check 202 1 1 row202
  row203))

end StackBound.Strong
