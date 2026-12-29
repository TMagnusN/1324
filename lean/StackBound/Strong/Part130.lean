module

public import StackBound.Strong.Data
public import StackBound.Strong.Part126
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row520 : checkRows check 520 1 := by
  unfold checkRows
  decide +kernel
theorem row521 : checkRows check 521 1 := by
  unfold checkRows
  decide +kernel
theorem row522 : checkRows check 522 1 := by
  unfold checkRows
  decide +kernel
theorem row523 : checkRows check 523 1 := by
  unfold checkRows
  decide +kernel

theorem chunk130 : checkRows check 520 4 :=
  (@join check 520 2 2 (@join check 520 1 1 row520
  row521)
  (@join check 522 1 1 row522
  row523))

end StackBound.Strong
