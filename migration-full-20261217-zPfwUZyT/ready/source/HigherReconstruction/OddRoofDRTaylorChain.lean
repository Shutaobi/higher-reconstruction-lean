import HigherReconstruction.HHBCSourceGlobal
import HigherReconstruction.OddRoofDRTaylorDefectRelative
import HigherReconstruction.OddRoofDRTaylorDefectZero

/-! The entire actual relative Taylor chain equation, in every input and
output arity, with the literal coefficient identity and swap data explicit.
This is not by itself a square-zero, quasi-isomorphism or transfer result. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
open TargetAction DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxSynthPendingDepth 12
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)

theorem actual_global : SourceGlobal T o := by
  intro n l r z
  exact cut_source T o n l r z

theorem actual_chain (hEq : T.Equation o) (hSwap : Swap T) (n m : ℕ) :
    TaylorActualCore.left T n m = right T o n m := by
  cases m with
  | zero => exact zero_output T o n
  | succ m => exact undivided_positive T o hEq hSwap (actual_global T o) m n

#print axioms actual_global
#print axioms actual_chain
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
