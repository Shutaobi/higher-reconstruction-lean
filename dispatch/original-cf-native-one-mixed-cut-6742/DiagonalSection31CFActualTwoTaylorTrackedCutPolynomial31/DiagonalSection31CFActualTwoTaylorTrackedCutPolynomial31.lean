import HigherReconstruction.DiagonalSection31CFActualTwoTaylorTrackedSymbol31
import HigherReconstruction.DiagonalSection31CFActualRelativeOutputTrack31

/-! The actual signed polynomial of one ordered ground insertion
of a higher CF row into another. Both factors use the original chosen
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

def printedCFTwoTaylorTrackedCutPolynomial31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (l m r : List (Track J (E P))) (v : P.S) (t : ℤ) :
    MvPolynomial J k :=
  MvPolynomial.C (koszulSign k (Grid.index [c,d] * origin P.g (l.map Prod.fst))) *
    (∑ y ∈ (printedCFTwoTaylorColumn31 A o P c d (fun i => ((m.map Prod.fst).get i).1)).support,
      printedCFTwoTaylorTrackedSymbol31 A o P c d m y *
        printedCFTwoTaylorTrackedSymbol31 A o P a b
          (l ++ printedCFRelativeOutputTrack31 P m y::r) (v,t-y.2))

#print axioms printedCFTwoTaylorTrackedCutPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
