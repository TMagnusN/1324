module

public import StackBound.Strong.Data
public import StackBound.Strong.Part158
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row648 : checkRows check 648 1 := by
  unfold checkRows
  decide +kernel
theorem row649 : checkRows check 649 1 := by
  unfold checkRows
  decide +kernel
theorem row650 : checkRows check 650 1 := by
  unfold checkRows
  decide +kernel
theorem row651 : checkRows check 651 1 := by
  unfold checkRows
  decide +kernel

theorem chunk162 : checkRows check 648 4 :=
  (@join check 648 2 2 (@join check 648 1 1 row648
  row649)
  (@join check 650 1 1 row650
  row651))

end StackBound.Strong
