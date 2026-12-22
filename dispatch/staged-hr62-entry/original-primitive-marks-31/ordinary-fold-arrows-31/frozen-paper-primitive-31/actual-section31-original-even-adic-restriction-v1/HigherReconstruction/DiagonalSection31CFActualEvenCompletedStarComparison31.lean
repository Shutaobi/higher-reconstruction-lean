import HigherReconstruction.DiagonalSection31CFActualEvenCompletedStarRow31
import HigherReconstruction.DiagonalSection31CFActualEvenAdicRestriction31
import HigherReconstruction.OddRoofFlowPush

/-! Equality of the actual completed even evaluation, for every
positive polyvector: compare two adic limits by their exact same
factorial rows. This is not just a finite band equality on a word. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor (restrict)
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualEvenCompletedStarComparison31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W)
    (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (x : Poly k I) (hx : x ∈ Weight.Pos k I W 1) :
    restrict P ((Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5).star x hx) =
      ((Cubic.selected A o P).flow hW).star x := by
  let T := Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5
  let S := (Cubic.selected A o P).flow hW
  have hT : Reaches P .fixed (W:ℤ) 1 (T.pointRow x) (T.star x hx) :=
    (atOne_spec P ⟨T.pointRow x,T.pointRowAdic hx⟩).2
  have hS : Reaches P .even (W:ℤ) 1 (S.pointRow x) (S.star x) :=
    (S.point_grows hx).spec.2
  exact reaches_unique P (actualCFAdicRestrictionReaches31 P hT
    (printedCFActualEvenCompletedStarRow31 A o P hW hA5 x)) hS

#print axioms printedCFActualEvenCompletedStarComparison31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
