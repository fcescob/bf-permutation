import BF.Exterior
import BF.Slide

/-! This closed computation is the sole compiler-trusted step. It contains
no graph order parameter, program input, Python output or table of states. -/
namespace BF

/-- Start with both orientations of an adjacent C pair, then grow the
window from 2 to 11 names. `run` checks room for the next window before
each slide and the progress inequalities on every remaining board. -/
theorem windowCalculation : Slide.run survives advances 9 2 Slide.start = true := by
  native_decide

end BF
