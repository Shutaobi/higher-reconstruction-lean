import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedCutPolynomial31
import HigherReconstruction.DiagonalSection31OriginalOneBraceScalarCuts31

/-! Polynomial of one ACTUAL original native brace, on the original
ordered allCuts list. Its constituent cuts keep their native exterior
letters, fixed relative output exponent, and sign. -/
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


def printedCFActualTaylorTrackedBracePolynomial31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I)) (W : List (Track J (E P))) (v : P.S) (t : ℤ) :
    MvPolynomial J k :=
  ((HigherReconstruction.OddRoof.Taylor.allCuts W).map fun s =>
    printedCFActualTaylorTrackedCutPolynomial31 A o P js ks s.1 s.2.1 s.2.2 v t).sum

#print axioms printedCFActualTaylorTrackedBracePolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
