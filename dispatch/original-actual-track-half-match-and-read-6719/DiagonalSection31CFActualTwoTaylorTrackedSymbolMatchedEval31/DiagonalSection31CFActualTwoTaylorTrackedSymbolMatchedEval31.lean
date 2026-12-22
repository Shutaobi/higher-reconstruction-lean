import HigherReconstruction.DiagonalSection31CFActualTwoTaylorTrackedSymbol31
import HigherReconstruction.DiagonalSection31CFActualTrackHalfMatch31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorSameExterior31

/-! A matched row evaluates the same chosen canonical polynomial on
the same old exterior letters. This is the scalar read BEFORE its one
native whole-word crossing is multiplied. -/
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





theorem printedCFTwoTaylorTrackedSymbolMatchedEval31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) (a b : Key I)
    (m : List (Track J (E P))) (w : List (E P)) (u : J → k) (y : E P)
    (h : printedCFTrackHalfMatch31 P u m w) :
    MvPolynomial.eval u (printedCFTwoTaylorTrackedSymbol31 A o P a b m y) =
      MvPolynomial.eval (fun i : Fin w.length => ((w.get i).2:k)/2)
        (printedCFTwoTaylorColumn31 A o P a b (fun i => (w.get i).1) y) := by
  rw [printedCFTwoTaylorTrackedSymbolEval31]
  exact printedCFTwoTaylorEvalSameExterior31 A o P a b (m.map Prod.fst) w y
    (printedCFTrackHalfMatch_ext31 P u h) _ _ (printedCFTrackHalfMatch_get31 P u h)

#print axioms printedCFTwoTaylorTrackedSymbolMatchedEval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
