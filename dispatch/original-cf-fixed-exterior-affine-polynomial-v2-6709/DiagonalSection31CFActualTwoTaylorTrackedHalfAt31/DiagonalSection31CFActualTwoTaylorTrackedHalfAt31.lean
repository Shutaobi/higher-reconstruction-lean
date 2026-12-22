import HigherReconstruction.DiagonalSection31CFActualTwoTaylorTrackedSymbol31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorHalfRead31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorSameExterior31

/-! The exact odd half coefficient is the same affine-tracked
polynomial when evaluated at matched half exponents in the same
exterior positions. The sole extra factor is the original whole-word
crossing.  No polynomial equation or absence of a boundary is assumed. -/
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




theorem printedCFTwoTaylorTrackedSymbolHalfAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b : Key I) (m : List (Track J (E P))) (y : E P)
    (w : List (E P)) (u : J → k) (h : (m.map Prod.fst).map Prod.fst = w.map Prod.fst)
    (hAxis : ∀ i : Fin (m.map Prod.fst).length,
      ((w.get (Fin.cast (show (m.map Prod.fst).length = w.length from
        by simpa only [List.length_map] using congrArg List.length h) i)).2:k)/2 =
        MvPolynomial.eval u (printedCFTrackBaseArgs31 P m i)) :
    printedCFTwoTaylorHalf31 A o P a b w (y.1,2*y.2+charge true w) =
      koszulSign k (cross true P.g w) *
        MvPolynomial.eval u (printedCFTwoTaylorTrackedSymbol31 A o P a b m y) := by
  rw [printedCFTwoTaylorHalf_at31,printedCFTwoTaylorTrackedSymbolEval31]
  exact congrArg (fun x : k => koszulSign k (cross true P.g w)*x)
    (printedCFTwoTaylorEvalSameExterior31 A o P a b (m.map Prod.fst) w y h _ _ hAxis).symm

#print axioms printedCFTwoTaylorTrackedSymbolHalfAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
