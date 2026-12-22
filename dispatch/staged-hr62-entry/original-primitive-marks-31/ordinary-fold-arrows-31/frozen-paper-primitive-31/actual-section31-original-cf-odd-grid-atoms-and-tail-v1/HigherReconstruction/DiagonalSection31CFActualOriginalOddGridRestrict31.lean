import HigherReconstruction.DiagonalSection31CFActualOriginalSourceExpr31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfRestrict31
import HigherReconstruction.DiagonalSection31CFActualGridRestrictExtend31

/-! The same literal pi f|E0 connects the original output tables before
and after the same Laurent cutoff. In particular no chosen inverse up
to cohomology replaces the actual first Taylor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators


open HigherReconstruction.OddRoof.Taylor (restrict)

theorem printedCFOriginalOddGridRestrict31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) :
    (fun js => restrict P (printedCFOriginalGridTable31 A o P true js)) =
      printedCFOriginalGridTable31 A o P false := by
  funext js
  by_cases hj : js = []
  · subst js
    simp only [printedCFOriginalGridTable_nil31,map_zero]
  · rw [printedCFOriginalGridTable_pos31 A o P true js hj,
      printedCFOriginalGridTable_pos31 A o P false js hj]
    exact printedCFActualTaylorHalfRestrict31 A o P js

theorem printedCFOriginalOddGridExtendRestrict31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (u : Word k I) :
    restrict P (Grid.extend hW (printedCFOriginalGridTable31 A o P true) u) =
      Grid.extend hW (Cubic.selected A o P).map u := by
  rw [Grid.restrictExtend31,printedCFOriginalOddGridRestrict31,printedCFOriginalGridTable_even31]

#print axioms printedCFOriginalOddGridRestrict31
#print axioms printedCFOriginalOddGridExtendRestrict31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
