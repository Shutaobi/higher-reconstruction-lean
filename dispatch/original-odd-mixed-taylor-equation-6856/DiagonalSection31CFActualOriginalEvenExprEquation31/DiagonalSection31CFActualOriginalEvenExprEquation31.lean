import HigherReconstruction.DiagonalSection31CFActualOriginalTargetExpr31
import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.HHAngularGraphBoundary

/-! The only analytic input here is original CF A.5, for the same
selected real graph table. Its verified even Laurent extension gives
equality of the exact two finite expressions on the original even
basis. No odd analytic identity is an assumption. -/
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

theorem printedCFOriginalEvenExprEquation31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (hw : 1 < W) (h : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (j : Fin n → Key I) :
    printedCFOriginalExprEval31 A o P false (printedCFOriginalTargetExpr31 (k:=k) j) =
      printedCFOriginalExprEval31 A o P false (printedCFOriginalSourceExpr31 hw o j) := by
  rw [printedCFOriginalTargetExpr_eval31,printedCFOriginalSourceExpr_eval31,
    printedCFOriginalGridTable_even31]
  change Grid.LHS (Cubic.selected A o P).map j = Grid.RHS hw (Cubic.selected A o P).map o j
  have hh : Stokes.Configuration.A5 A o P := by
    exact (Stokes.Configuration.Unsuspend.dictionary A o P).mp h
  have hPoly : (Cubic.selected A o P).PolynomialIdentity := (Stokes.Configuration.polynomial_iff A o P).mp hh
  have hEven : Grid.LHS (Cubic.selected A o P).map j =
      sourceBoundary (Cubic.selected A o P).map o j :=
    (Cubic.selected A o P).all_laurent hPoly j
  rw [source_eq hw] at hEven
  exact hEven

#print axioms printedCFOriginalEvenExprEquation31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
