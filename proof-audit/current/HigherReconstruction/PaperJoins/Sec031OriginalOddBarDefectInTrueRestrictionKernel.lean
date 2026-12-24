import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.OddRoofComplex
import HigherReconstruction.DiagonalNormalSingleton

/-! The original signed singleton's bar differential restricts to exactly zero
on the actual even algebra. This says the obstruction lies in ker ρ, not
that the odd differential itself vanishes. No grade, normalizedness,
homotopy, Stokes equation, or closedness is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.Unfold
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

theorem original_odd_physical_singleton_bar_defect_restricts_to_zero31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) :
    HigherReconstruction.OddRoof.Taylor.restrict P
      (HigherReconstruction.OddRoof.Taylor.δ (HigherReconstruction.OddRoof.Taylor.dg₁ P)
        (Weight.deg j.s j.r)
        (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j]))) = 0 := by
  rw [HigherReconstruction.OddRoof.Taylor.restrict_δ,
    original_named_move_restricts_to_singleton31]
  exact HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton_closed P o j

#print axioms original_odd_physical_singleton_bar_defect_restricts_to_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
