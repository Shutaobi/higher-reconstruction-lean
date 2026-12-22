import HigherReconstruction.DiagonalSelectedTwOriginal
import HigherReconstruction.DiagonalSection31OriginalOrderedContactViaSingleDR31
import HigherReconstruction.DiagonalSection31PublishedRealCFEquation731
import HigherReconstruction.DiagonalSection31RealNormalizedA5Application31
import HigherReconstruction.DiagonalBRTVPublishedSameArrowCrossing31

/-! The final complex normalized contact application and the original
Equation profile read, starting only from the exact recovered residual dg
comparison of these two normalizations. It is independent of how that
comparison was obtained from the original supported dg Morita input. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar
open Characteristic.K.HExt.Unary.Monomial
open ContactDescent.Small.Bridge (PublishedSingleArrowHomotopyInverse31 Uniqueness
  crossing_from_published_same_arrow_inverse31)
open Axis.MatrixBar.FirstJet
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open DiagonalPowerBoxes

variable {I I' R R' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra ℂ R] [_root_.Algebra ℂ R']

theorem originalProfile_complex_of_recovered_with_publishedInputs21
    (E : Equation ℂ I R) (F : Equation ℂ I' R') (M : Morse ℂ)
    (r : (E.split M).normalized.Recovered (F.split M).normalized)
    (cf : Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels (E.split M).normalized.residual))
    (inverse : PublishedSingleArrowHomotopyInverse31.{0,0} ℂ)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : Stage.Shift.DR.Simplicial.Equivalences ℂ (E.split M).normalized.residual) :
    E.OriginalProfile F M := by
  let A := (E.split M).normalized
  let B := (F.split M).normalized
  let μ := Star.actualRealAnalytic31
  have hμ : Cross.Matrix.Intrinsic.NormalizedInput μ (fixedLabels A.residual) :=
    Cross.Matrix.Intrinsic.actualRealNormalizedInput_of_publishedEquation7_31 _ cf
  have law : Unsuspend.PropositionA5 μ (fixedLabels A.residual) (A.ordered ℝ) :=
    A.originalSection31A5OfRealNormalizedInput31 μ hμ
  have h := A.from_ordered_complex_via_single_dr31 B μ Complex.ofRealHom law
    (B.ordered ℂ) (crossing_from_published_same_arrow_inverse31 inverse) cmp cos dr r
  have c : E.ResidualContact F M := h.2.2
  have o : (E.split M).o.isSome = (F.split M).o.isSome := h.2.1
  exact ⟨c, ((E.split M).parity_iff (F.split M)).mpr o⟩

#print axioms originalProfile_complex_of_recovered_with_publishedInputs21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
