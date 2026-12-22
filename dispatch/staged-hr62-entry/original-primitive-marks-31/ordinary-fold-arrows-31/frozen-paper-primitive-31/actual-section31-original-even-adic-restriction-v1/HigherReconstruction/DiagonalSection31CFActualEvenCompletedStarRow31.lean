import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorStar31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridRestrict31

/-! The entire factorial row of the genuine completed fixed rule reads
back as the same original even row, for an arbitrary polyvector x,
not merely the particular potential -uh. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor (restrict)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualEvenCompletedStarRow31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W)
    (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P) (x : Poly k I) (n : ℕ) :
    restrict P ((Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5).pointRow x n) =
      ((Cubic.selected A o P).flow hW).pointRow x n := by
  rw [Grid.FixedCompletedTaylorData31.pointRow,map_smul,
    Grid.printedCFFixedCompletedTaylorData_at31,printedCFOriginalOddGridExtendRestrict31]
  rfl

#print axioms printedCFActualEvenCompletedStarRow31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
