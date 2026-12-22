import HigherReconstruction.DiagonalSection31CFActualTwoTaylorHalfCutSupport31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorOddCutAtom31

/-! At one fixed original ordered cut, the true odd native finite
support is grouped by the original inner polynomial letter. The outer
relative exponent is forced to be final offset minus inner offset; it
is not a new independent index. The single native crossing can now be
pulled outside this exact support sum. -/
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




def printedCFTwoTaylorOddCutUnsigned31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (l m r : List (E P)) (y : E P) (v : P.S) (t : ℤ) : k :=
  let z : E P := (y.1,2*y.2+charge true m)
  let u := l ++ z::r
  MvPolynomial.eval (fun i : Fin m.length => ((m.get i).2:k)/2)
      (printedCFTwoTaylorColumn31 A o P c d (fun i => (m.get i).1) y) *
    MvPolynomial.eval (fun i : Fin u.length => ((u.get i).2:k)/2)
      (printedCFTwoTaylorColumn31 A o P a b (fun i => (u.get i).1) (v,t-y.2))

theorem printedCFTwoTaylorOddCutSumAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (l m r : List (E P)) (v : P.S) (t : ℤ) :
    let w := l ++ (m ++ r)
    koszulSign k (Grid.index [c,d] * degree (wt true P.g) l) *
      (Finsupp.linearCombination k (fun z => printedCFTwoTaylorHalf31 A o P a b (l ++ z::r))
        (printedCFTwoTaylorHalf31 A o P c d m)) (v,2*t+charge true w) =
    koszulSign k (cross true P.g w + Grid.index [c,d] * origin P.g l) *
      (∑ y ∈ (printedCFTwoTaylorColumn31 A o P c d (fun i => (m.get i).1)).support,
        printedCFTwoTaylorOddCutUnsigned31 A o P a b c d l m r y v t) := by
  intro w
  rw [printedCFTwoTaylorHalfCutSupportAt31,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simpa only [printedCFTwoTaylorOddCutUnsigned31,Prod.fst,Prod.snd,sub_add_cancel,mul_assoc] using
    printedCFTwoTaylorOddCutAtom31 A o P a b c d l m r y (v,t-y.2)

#print axioms printedCFTwoTaylorOddCutSumAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
