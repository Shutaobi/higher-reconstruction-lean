import HigherReconstruction.HRMarkedOriginalNativePrismLiftRead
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

def auditOriginalPrismLiftTerms (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    TermsAt (Table.single (ordinaryAlgebra b)) ((p-1)+1) :=
  DiagonalBar.Paint.Signed.read (fullFrame b) (audit_original_prism_lift_weight C c)

def auditOriginalPrismAlong (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    AuditAlongTerms C.smallArrow ((p-1)+1) :=
  fun {_ _ n} w _ => auditSeamPrism C.smallArrow c.terms w n

theorem audit_original_prism_lift_terms_relative (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    (auditAlongFromTarget C.smallArrow (auditOriginalPrismLiftTerms C c) :
      AuditAlongTerms C.smallArrow ((p-1)+1)) =
      (fun {_ _ m} w hw => auditOriginalPrismAlong C c w (n:=m) hw) := by
  funext x y n w hw
  have hW : (w.map C.smallArrow).deg+((p-1)+1)=n := by rw [deg_map,hw]
  apply (fullFrame b).injective n
  change (fullFrame b).encode n (auditOriginalPrismLiftTerms C c (w.map C.smallArrow) hW) =
    (fullFrame b).encode n (auditSeamPrism C.smallArrow c.terms w n)
  have H := (DiagonalBar.Paint.Signed.reads (fullFrame b)
    (audit_original_prism_lift_weight C c)) (w.map C.smallArrow) hW
  change (fullFrame b).encode n (auditOriginalPrismLiftTerms C c (w.map C.smallArrow) hW) =
    corestrict (auditOriginalPrismLift C c (spell (fullFrame b) (w.map C.smallArrow))) at H
  rw [audit_original_small_arrow_spell C w] at H
  exact H.trans (audit_original_prism_lift_word_read C c w hw)

theorem audit_original_prism_lift_diff_read (c : Walk.Cycle (glue C.smallArrow) (p+1))
    (w : Walk (Table.single (algebra C.ad)) x y) (hw : w.deg+((p-1)+1)=n) :
    corestrict ((fullSource b).bar.diff (p-1) (auditOriginalPrismLift C c)
      ((toFull C.ad).arrow.f (spell (frame C.ad) w))) =
      (fullFrame b).encode (n+1) (auditAlongRhs C.smallArrow (auditOriginalPrismAlong C c) w
          (n:=n+1) (by omega) -
        ((Table.single (ordinaryAlgebra b)).hom (C.smallArrow.obj x) (C.smallArrow.obj y)).d n
          (auditSeamPrism C.smallArrow c.terms w n)) := by
  have hW : (w.map C.smallArrow).deg+((p-1)+1)=n := by rw [deg_map,hw]
  have hRead : DiagonalBar.Paint.Signed.Reads (p:=p-1) (fullFrame b)
      (fun {_ _ m} u h => auditOriginalPrismLiftTerms C c u (n:=m) h)
      (corestrict.comp (auditOriginalPrismLift C c)) :=
    DiagonalBar.Paint.Signed.reads (fullFrame b) (audit_original_prism_lift_weight C c)
  have H := DiagonalBar.Paint.Signed.Reads.defect hRead (w.map C.smallArrow) hW
  rw [DiagonalBar.Ordered.defect_symbol _ (audit_original_prism_lift_form C c)] at H
  change _ = corestrict ((fullSource b).bar.diff (p-1) (auditOriginalPrismLift C c)
    (spell (fullFrame b) (w.map C.smallArrow))) at H
  rw [← audit_original_small_arrow_spell C w,← H]
  have hr : w.deg+((p-1)+1)+1=n+1 := congrArg (·+1) hw
  have hR₀ := audit_along_rhs_read C.smallArrow (auditOriginalPrismLiftTerms C c) w (n:=n+1) hr
  have hR₁ := congrArg (fun f : AuditAlongTerms C.smallArrow ((p-1)+1) =>
      auditAlongRhs C.smallArrow f w (n:=n+1) hr)
    (audit_original_prism_lift_terms_relative C c)
  have e : auditOriginalPrismLiftTerms C c (w.map C.smallArrow) hW =
      auditSeamPrism C.smallArrow c.terms w n :=
    congrArg (fun f : AuditAlongTerms C.smallArrow ((p-1)+1) => f w (n:=n) hw)
      (audit_original_prism_lift_terms_relative C c)
  exact congrArg ((fullFrame b).encode (n+1))
    (congrArg₂ (fun u v : (ordinaryAlgebra b).c.X (n+1) => u-v)
      (hR₀.symm.trans hR₁)
      (congrArg (((Table.single (ordinaryAlgebra b)).hom (C.smallArrow.obj x) (C.smallArrow.obj y)).d n) e))

#print axioms audit_original_prism_lift_terms_relative
#print axioms audit_original_prism_lift_diff_read
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
