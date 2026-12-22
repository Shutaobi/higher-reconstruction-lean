import HigherReconstruction.OddRoofDRTaylorChain
import HigherReconstruction.OddRoofDRSelected

/-! The relative chain equation for the one literal selected angular series.
Its equation and symmetry come from the same normalized geometric CF
identity; neither is accepted as a separate hypothesis. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

theorem selected_chain (hw : 1 < W)
    (s : Seven (augment (Configuration.raw A o P)) o) (n m : ℕ) :
    Homogeneous.Collector.TaylorActualCore.left ((Cubic.selected A o P).flow hw) n m =
    Homogeneous.Collector.TaylorDefect.right ((Cubic.selected A o P).flow hw) o n m := by
  have h := selected_dg A o P hw s
  exact Homogeneous.Collector.TaylorDefect.actual_chain _ o h.commutes
    ((swap_iff _).mpr h.symmetric) n m

#print axioms selected_chain
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
