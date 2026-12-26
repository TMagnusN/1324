module

public import StackBound.Strong.Data
public import StackBound.Strong.Part039
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row172 : checkRows check 172 1 := by
  unfold checkRows
  decide +kernel
theorem row173 : checkRows check 173 1 := by
  unfold checkRows
  decide +kernel
theorem row174 : checkRows check 174 1 := by
  unfold checkRows
  decide +kernel
theorem row175 : checkRows check 175 1 := by
  unfold checkRows
  decide +kernel

theorem chunk43 : checkRows check 172 4 :=
  (@join check 172 2 2 (@join check 172 1 1 row172
  row173)
  (@join check 174 1 1 row174
  row175))

end StackBound.Strong
