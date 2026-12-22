import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedSymbol31
import HigherReconstruction.DiagonalSection31CFActualRelativeOutputTrack31

/-! The actual signed polynomial of one ordered ground insertion
of a actual CF row into another. Both factors use the original chosen
Taylor columns. At each inner tag y, the outer column moves by the exact
block sum + y.2, and its output offset is the fixed final t minus y.2. -/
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

def printedCFActualTaylorTrackedCutPolynomial31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I)) (l m r : List (Track J (E P))) (v : P.S) (t : ℤ) :
    MvPolynomial J k :=
  MvPolynomial.C (koszulSign k (Grid.index ks * origin P.g (l.map Prod.fst))) *
    (∑ y ∈ (printedCFActualTaylorColumn31 A o P ks (fun i => ((m.map Prod.fst).get i).1)).support,
      printedCFActualTaylorTrackedSymbol31 A o P ks m y *
        printedCFActualTaylorTrackedSymbol31 A o P js
          (l ++ printedCFRelativeOutputTrack31 P m y::r) (v,t-y.2))

#print axioms printedCFActualTaylorTrackedCutPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
