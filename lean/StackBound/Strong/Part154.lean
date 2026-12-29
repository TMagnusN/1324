module

public import StackBound.Strong.Data
public import StackBound.Strong.Part150
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row616 : checkRows check 616 1 := by
  unfold checkRows
  decide +kernel
theorem row617 : checkRows check 617 1 := by
  unfold checkRows
  decide +kernel
theorem row618 : checkRows check 618 1 := by
  unfold checkRows
  decide +kernel
theorem row619 : checkRows check 619 1 := by
  unfold checkRows
  decide +kernel

theorem chunk154 : checkRows check 616 4 :=
  (@join check 616 2 2 (@join check 616 1 1 row616
  row617)
  (@join check 618 1 1 row618
  row619))

end StackBound.Strong
