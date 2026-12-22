import HigherReconstruction.DiagonalSection31CFActualOriginalExpressions31
import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedSymbolMatchedEval31
import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedBraceOddAt31

/-! Each actual odd generator has its own unchanged signed affine
read, with exactly the one common crossing of the WHOLE native ground
word. No generator is dropped or replaced on the odd side. -/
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



theorem printedCFOriginalGenOddAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (g : PrintedCFOriginalGen31 I) (W : List (Track J (E P)))
    (u : J → k) (v : P.S) (t : ℤ)
    (hAxis : ∀ z ∈ W, MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P z) = (z.1.2:k)/2) :
    let w := W.map Prod.fst
    printedCFOriginalGenEval31 A o P true g w (v,2*t+charge true w) =
      koszulSign k (cross true P.g w) *
        MvPolynomial.eval u (printedCFOriginalGenPolynomial31 A o P W v t g) := by
  cases g with
  | row js =>
    intro w
    have hM : printedCFTrackHalfMatch31 P u W w := printedCFTrackHalfMatch_ofAxis31 P u W hAxis
    have h := printedCFActualTaylorTrackedSymbolMatchedEval31 A o P js W w u (v,t) hM
    change printedCFActualTaylorHalf31 A o P js w (v,2*t+charge true w) =
      koszulSign k (cross true P.g w) * MvPolynomial.eval u
        (printedCFActualTaylorTrackedSymbol31 A o P js W (v,t))
    exact (printedCFActualTaylorHalf_at31 A o P js w (⟨v,t⟩ : E P)).trans
      (congrArg (fun z : k => koszulSign k (cross true P.g w) * z) h.symm)
  | insert js ks => exact printedCFActualTaylorTrackedBraceOddAt31 A o P js ks W u v t hAxis

#print axioms printedCFOriginalGenOddAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
