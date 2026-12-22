import HigherReconstruction.HRMarkedNativePrismAllInputs
import HigherReconstruction.HRMarkedNativeRelativeLift
import HigherReconstruction.HRMarkedOriginalStrictJointFits
import HigherReconstruction.HRMarkedRelativeWalkFaces
import HigherReconstruction.DiagonalSignedDefect

/-!
# Read the real native defect of the actual graph prism

The reduced/ordinary frames are the original C.ad frames. The
target extension is taken through their original filtered
contraction. Its native coboundary reads the exact relative RHS
minus the ordinary output differential, on each original word.
No equality of that difference with the endpoint error is assumed.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar.Paint.Signed Table.Walk Table.Graph
open Arity
open DiagonalBar.Ordered
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
  {p n : ℤ} {x y : Unit}
set_option maxHeartbeats 4400000
set_option maxRecDepth 8100

def auditOriginalPrismLift (c : Walk.Cycle (glue C.smallArrow) (p+1)) :=
  (comparison C.ad).auditNativeRelativeLift (p-1)
    (auditNativeGraphPrism (frame C.ad) (fullFrame b) C.smallArrow c.terms)

theorem audit_original_prism_lift_form (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    HigherReconstruction.Characteristic.Form (MatrixBar.g (k:=k) (T:=(∅ : Finset I)))
      (p-1) (auditOriginalPrismLift C c) := by
  apply (comparison C.ad).audit_native_relative_lift_form
  intro i w hw
  have r : p+1-2=p-1 := by omega
  simpa only [r] using
    (audit_native_graph_prism_shift (frame C.ad) (fullFrame b) C.smallArrow c.terms hw)

theorem audit_original_prism_lift_weight (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    DiagonalBar.Ordered.Weight (MatrixBar.g (k:=k) (T:=(∅ : Finset I)))
      (p-1) (corestrict.comp (auditOriginalPrismLift C c)) := by
  intro w
  exact DiagonalBar.from_word ((audit_original_prism_lift_form C c).grade (word_grade _ w))

theorem audit_original_prism_lift_word_read (c : Walk.Cycle (glue C.smallArrow) (p+1))
    (w : Walk (Table.single (algebra C.ad)) x y) (hw : w.deg+((p-1)+1)=n) :
    corestrict (auditOriginalPrismLift C c ((toFull C.ad).arrow.f (spell (frame C.ad) w))) =
      (fullFrame b).encode n (auditSeamPrism C.smallArrow c.terms w n) := by
  have H := (comparison C.ad).audit_native_relative_lift_read (p:=p-1)
    (auditNativeGraphPrism (frame C.ad) (fullFrame b) C.smallArrow c.terms) (spell (frame C.ad) w)
  exact H.trans (audit_native_prism_all_input_read (frame C.ad) (fullFrame b) C.smallArrow
    c.terms c.linear w (by omega)).symm


#print axioms audit_original_prism_lift_form
#print axioms audit_original_prism_lift_weight
#print axioms audit_original_prism_lift_word_read
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
