import HigherReconstruction.DiagonalSection31CFActualOriginalExprEvenImpliesOdd31
import HigherReconstruction.DiagonalSection31CFActualOriginalEvenExprEquation31

/-! The literal odd Laurent extension satisfies the original mixed
Taylor equation at the exact same native rows. This is deduced from the
named EVEN CF A.5 for the selected chart and the original fixed signed
polynomial reads. Neither an odd Taylor identity nor its mixed
coefficient formula is assumed. The assertion here is the raw mixed
equation on all original keys and native ground words, not the separate
filtered quasi-isomorphism or Maurer–Cartan descent theorem. -/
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





open scoped BigOperators




open scoped BigOperators Classical



variable {n W : ℕ}

theorem printedCFActualOddMixedTaylorEquation31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (hw : 1 < W) (h : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (j : Fin n → Key I) :
    printedCFOriginalGridLHS31 P true (printedCFOriginalGridTable31 A o P true) j =
      Grid.RHS hw (printedCFOriginalGridTable31 A o P true) o j := by
  rw [← printedCFOriginalTargetExpr_eval31,← printedCFOriginalSourceExpr_eval31]
  exact printedCFOriginalExprEvenImpliesOdd31 A o P _ _
    (printedCFOriginalEvenExprEquation31 A o P hw h j)

#print axioms printedCFActualOddMixedTaylorEquation31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
