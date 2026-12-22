import HigherReconstruction.DiagonalSection31CFActualTwoTaylorTrackedCutAtInt31
import HigherReconstruction.DiagonalSection31CFActualTwoRowSignedOrderedCoeff31

/-! Polynomial identity for one actual higher mixed ground cut: the
coefficient of the original normalized EVEN signed cut is the same
polynomial as the concrete finite ODD composition after removing the
single crossing. The old ordered cut, both higher Taylor rows, original
final relative tag, and both baselines are unchanged. -/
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


def printedCFTwoTaylorEvenCutColumn31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (l m r : List (Track J (E P))) :
    PrintedCFFirstFiniteColumn31 P J :=
  Classical.choose (printedCFTwoTaylorSignedCutFiniteAt31 A o P a b c d l m r).exists

theorem printedCFTwoTaylorTrackedCutPolynomial_eq_original31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) (a b c d : Key I)
    (l m r : List (Track J (E P))) (v : P.S) (t : ℤ) :
    let W := l ++ (m ++ r)
    printedCFTwoTaylorTrackedCutPolynomial31 A o P a b c d l m r v t =
      printedCFTwoTaylorEvenCutColumn31 A o P a b c d l m r
        (v,t+(W.map (fun z => z.1.2)).sum) := by
  intro W
  let y : E P := (v,t+(W.map (fun z => z.1.2)).sum)
  apply sub_eq_zero.mp
  apply nat_grid
  intro q
  let u : Var J := fun p => (q p:ℤ)
  rw [atZ,map_sub,sub_eq_zero]
  have hcut := printedCFTwoTaylorTrackedCutAtInt31 A o P a b c d l m r u v t
  have hcol := (Classical.choose_spec
    (printedCFTwoTaylorSignedCutFiniteAt31 A o P a b c d l m r).exists).2 u y
  exact hcut.symm.trans hcol

#print axioms printedCFTwoTaylorTrackedCutPolynomial_eq_original31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
