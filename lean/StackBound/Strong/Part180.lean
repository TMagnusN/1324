module

public import StackBound.Strong.Data
public import StackBound.Strong.Part176
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row720 : checkRows check 720 1 := by
  unfold checkRows
  decide +kernel
theorem row721 : checkRows check 721 1 := by
  unfold checkRows
  decide +kernel
theorem row722 : checkRows check 722 1 := by
  unfold checkRows
  decide +kernel
theorem row723 : checkRows check 723 1 := by
  unfold checkRows
  decide +kernel

theorem chunk180 : checkRows check 720 4 :=
  (@join check 720 2 2 (@join check 720 1 1 row720
  row721)
  (@join check 722 1 1 row722
  row723))

end StackBound.Strong
