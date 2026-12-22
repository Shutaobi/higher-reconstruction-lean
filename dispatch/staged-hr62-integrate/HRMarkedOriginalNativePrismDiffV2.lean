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
open Arity Ordered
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
    Form (MatrixBar.g (k:=k) (T:=(∅ : Finset I))) (p-1) (auditOriginalPrismLift C c) := by
  apply (comparison C.ad).audit_native_relative_lift_form
  have r : p+1-2=p-1 := by omega
  simpa only [r] using
    audit_native_graph_prism_shift (frame C.ad) (fullFrame b) C.smallArrow c.terms

theorem audit_original_prism_lift_weight (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    Weight (MatrixBar.g (k:=k) (T:=(∅ : Finset I))) (p-1) (corestrict.comp (auditOriginalPrismLift C c)) := by
  intro w
  exact from_word ((audit_original_prism_lift_form C c).grade (word_grade _ w))

theorem audit_original_prism_lift_word_read (c : Walk.Cycle (glue C.smallArrow) (p+1))
    (w : Walk (Table.single (algebra C.ad)) x y) (hw : w.deg+((p-1)+1)=n) :
    corestrict (auditOriginalPrismLift C c ((toFull C.ad).arrow.f (spell (frame C.ad) w))) =
      (fullFrame b).encode n (auditSeamPrism C.smallArrow c.terms w n) := by
  unfold auditOriginalPrismLift
  rw [BarArrow.Contraction.audit_native_relative_lift_read]
  exact (audit_native_prism_all_input_read (frame C.ad) (fullFrame b) C.smallArrow
    c.terms c.linear w (by omega)).symm

def auditOriginalPrismLiftTerms (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    TermsAt (Table.single (ordinaryAlgebra b)) ((p-1)+1) :=
  read (fullFrame b) (audit_original_prism_lift_weight C c)

def auditOriginalPrismAlong (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    AuditAlongTerms C.smallArrow ((p-1)+1) :=
  fun {_ _ n} w _ => auditSeamPrism C.smallArrow c.terms w n

theorem audit_original_prism_lift_terms_relative (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    (auditAlongFromTarget C.smallArrow (auditOriginalPrismLiftTerms C c) :
      AuditAlongTerms C.smallArrow ((p-1)+1)) = auditOriginalPrismAlong C c := by
  funext x y n w hw
  have hW : (w.map C.smallArrow).deg+((p-1)+1)=n := by rw [deg_map,hw]
  apply (fullFrame b).injective n
  change (fullFrame b).encode n (auditOriginalPrismLiftTerms C c (w.map C.smallArrow) hW) =
    (fullFrame b).encode n (auditSeamPrism C.smallArrow c.terms w n)
  rw [(reads (fullFrame b) (audit_original_prism_lift_weight C c)) (w.map C.smallArrow) hW,
    audit_original_small_arrow_spell C w]
  exact audit_original_prism_lift_word_read C c w hw

theorem audit_original_prism_lift_diff_read (c : Walk.Cycle (glue C.smallArrow) (p+1))
    (w : Walk (Table.single (algebra C.ad)) x y) (hw : w.deg+((p-1)+1)=n) :
    corestrict ((fullSource b).bar.diff (p-1) (auditOriginalPrismLift C c)
      ((toFull C.ad).arrow.f (spell (frame C.ad) w))) =
      (fullFrame b).encode (n+1) (auditAlongRhs C.smallArrow (auditOriginalPrismAlong C c) w
          (n:=n+1) (by omega) -
        ((Table.single (ordinaryAlgebra b)).hom (C.smallArrow.obj x) (C.smallArrow.obj y)).d n
          (auditSeamPrism C.smallArrow c.terms w n)) := by
  have hW : (w.map C.smallArrow).deg+((p-1)+1)=n := by rw [deg_map,hw]
  have H := (reads (fullFrame b) (audit_original_prism_lift_weight C c)).defect (w.map C.smallArrow) hW
  rw [Ordered.defect_symbol _ (audit_original_prism_lift_form C c)] at H
  change _ = corestrict ((fullSource b).bar.diff (p-1) (auditOriginalPrismLift C c)
    (spell (fullFrame b) (w.map C.smallArrow))) at H
  rw [← audit_original_small_arrow_spell C w,← H]
  change (fullFrame b).encode (n+1) (rhs (auditOriginalPrismLiftTerms C c) (w.map C.smallArrow)
      (n:=n+1) _ - _ ) = _
  rw [← audit_along_rhs_read C.smallArrow (auditOriginalPrismLiftTerms C c) w (n:=n+1) (by omega)]
  have e : auditOriginalPrismLiftTerms C c (w.map C.smallArrow) hW =
      auditSeamPrism C.smallArrow c.terms w n :=
    congrArg (fun f : AuditAlongTerms C.smallArrow ((p-1)+1) => f w (n:=n) hw)
      (audit_original_prism_lift_terms_relative C c)
  rw [audit_original_prism_lift_terms_relative C c,e]

#print axioms audit_original_prism_lift_form
#print axioms audit_original_prism_lift_word_read
#print axioms audit_original_prism_lift_terms_relative
#print axioms audit_original_prism_lift_diff_read
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
