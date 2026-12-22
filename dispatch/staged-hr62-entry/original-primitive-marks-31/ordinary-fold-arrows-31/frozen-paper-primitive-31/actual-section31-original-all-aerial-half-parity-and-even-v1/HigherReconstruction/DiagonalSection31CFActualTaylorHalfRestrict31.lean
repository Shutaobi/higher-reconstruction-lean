import HigherReconstruction.DiagonalSection31CFActualTaylorHalfOnEven31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfFixed31
import HigherReconstruction.DiagonalSection31CFActualDoubleOutputCoeff31
import HigherReconstruction.OddRoofDG

/-! Restrict the actual half Taylor of each aerial list through the
original even subalgebra inclusion. This compares the whole genuine
cochain; the native multiplication, differential and bracket restriction
operators may consume the proved Fixed condition. -/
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
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators




open HigherReconstruction.OddRoof.Taylor

theorem printedCFActualTaylorHalfRestrict31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) :
    restrict P (printedCFActualTaylorHalf31 A o P js) = TaylorAt A o P js := by
  funext w
  apply Finsupp.ext
  intro y
  rw [restrict_coefficient P (printedCFActualTaylorHalfFixed31 A o P js)]
  change printedCFActualTaylorHalf31 A o P js (twiceInput w) (y.1,2*y.2) = _
  rw [printedCFActualTaylorHalfOnEven31,printedCFDoubleSameCoeff31]

#print axioms printedCFActualTaylorHalfRestrict31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
