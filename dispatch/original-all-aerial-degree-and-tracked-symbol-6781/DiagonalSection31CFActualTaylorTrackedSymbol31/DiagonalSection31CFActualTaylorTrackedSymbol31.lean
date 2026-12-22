import HigherReconstruction.DiagonalSection31CFActualTwoTaylorTrackedSymbol31
import HigherReconstruction.DiagonalSection31CFActualTaylorFixedSymbol31

/-! Substitute the actual tracked affine period in the one original
finite higher Taylor coefficient, retaining the exact exterior ground
word and output offset.  This is a polynomial in the shared axes, not
only a witness of separately polynomial integer-grid values. -/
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




def printedCFActualTaylorTrackedSymbol31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (m : List (Track J (E P))) (y : E P) : MvPolynomial J k :=
  MvPolynomial.aeval (printedCFTrackBaseArgs31 P m)
    (printedCFActualTaylorColumn31 A o P js (fun i => ((m.map Prod.fst).get i).1) y)

theorem printedCFActualTaylorTrackedSymbolEval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (m : List (Track J (E P))) (y : E P) (u : J → k) :
    MvPolynomial.eval u (printedCFActualTaylorTrackedSymbol31 A o P js m y) =
      MvPolynomial.eval (fun i => MvPolynomial.eval u (printedCFTrackBaseArgs31 P m i))
        (printedCFActualTaylorColumn31 A o P js (fun i => ((m.map Prod.fst).get i).1) y) :=
  printedCFCutEvalSubst31 _ _ _

#print axioms printedCFActualTaylorTrackedSymbolEval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
