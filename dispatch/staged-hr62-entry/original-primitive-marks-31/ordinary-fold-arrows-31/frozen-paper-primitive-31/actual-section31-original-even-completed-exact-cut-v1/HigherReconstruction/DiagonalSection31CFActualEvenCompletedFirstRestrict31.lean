import HigherReconstruction.DiagonalSection31CFActualEvenCompletedFirstAtCut31
import HigherReconstruction.DiagonalSection31CFActualExactFirstCutRead31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridRestrict31

/-! Read the same exact signed CF cut against the original E₀ completion
and its existing coefficientwise odd-to-even restriction. This is an
identity on a positive exact cut, not an identification of filtrations. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor (restrict)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualEvenCompletedFirstRestrict31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (d a e : ℤ)
    (hc : 1 ≤ -(W:ℤ)*a+e) (x : (Cut.source k I e ({a} : Set ℤ)).X d) :
    ((Cubic.selected A o P).flow hW).first (d-1)
      (Cut.unrestrictedSourcePoly31 o W d a e x).val =
    restrict P (printedCFActualExactFirstAtCut31 A o P d a e x) :=
  (printedCFActualEvenCompletedFirstAtCut31 A o P hW d a e hc x).trans
    (printedCFActualExactFirstAtCut_restrict31 A o P d a e x).symm

theorem printedCFActualEvenCompletedFirstReadsFixedCut31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (d a e : ℤ)
    (hc : 1 ≤ -(W:ℤ)*a+e) (x : (Cut.source k I e ({a} : Set ℤ)).X d) :
    restrict P (Grid.extend hW (printedCFOriginalGridTable31 A o P true)
      [(d-1,(Cut.unrestrictedSourcePoly31 o W d a e x).val)]) =
    restrict P (printedCFActualExactFirstAtCut31 A o P d a e x) := by
  rw [printedCFOriginalOddGridExtendRestrict31]
  exact printedCFActualEvenCompletedFirstRestrict31 A o P hW d a e hc x

#print axioms printedCFActualEvenCompletedFirstRestrict31
#print axioms printedCFActualEvenCompletedFirstReadsFixedCut31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
