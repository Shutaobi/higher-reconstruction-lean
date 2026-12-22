import HigherReconstruction.DiagonalSection31CFActualTrackedAxisPolynomial31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorFixedSymbol31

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




def printedCFTrackBaseArgs31 (P : Palette k I) (m : List (Track J (E P))) :
    Fin (m.map Prod.fst).length → MvPolynomial J k :=
  fun i => printedCFTrackAxisPolynomial31 P
    (m.get ⟨i.val,by simpa only [List.length_map] using i.isLt⟩)

def printedCFTwoTaylorTrackedSymbol31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b : Key I) (m : List (Track J (E P))) (y : E P) : MvPolynomial J k :=
  MvPolynomial.aeval (printedCFTrackBaseArgs31 P m)
    (printedCFTwoTaylorColumn31 A o P a b (fun i => ((m.map Prod.fst).get i).1) y)

theorem printedCFTwoTaylorTrackedSymbolEval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b : Key I) (m : List (Track J (E P))) (y : E P) (u : J → k) :
    MvPolynomial.eval u (printedCFTwoTaylorTrackedSymbol31 A o P a b m y) =
      MvPolynomial.eval (fun i => MvPolynomial.eval u (printedCFTrackBaseArgs31 P m i))
        (printedCFTwoTaylorColumn31 A o P a b (fun i => ((m.map Prod.fst).get i).1) y) :=
  printedCFCutEvalSubst31 _ _ _

#print axioms printedCFTwoTaylorTrackedSymbolEval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
