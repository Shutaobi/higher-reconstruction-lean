import HigherReconstruction.HRMarkedActualGraphPrismAllWords
import HigherReconstruction.HRMarkedOriginalNativePrismDiff
import HigherReconstruction.HRMarkedOriginalGraphNativeError

/-! Normalize the actual graph prism with its prescribed Koszul sign.
Both sides are read on the same native word in the original C.ad
BarArrow; no arbitrary graph comparison maps occur in these equations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian DiagonalWeights DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar.Paint.Signed Table.Walk Table.Graph
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
  {p n : ℤ}

theorem audit_original_prism_defect_sign_word (c : Walk.Cycle (glue C.smallArrow) (p+1))
    (w : Walk (Table.single (algebra C.ad)) () ()) (hw : w.deg+((p-1)+1)=n) :
    corestrict ((fullSource b).bar.diff (p-1) (auditOriginalPrismLift C c)
      ((toFull C.ad).arrow.f (spell (frame C.ad) w))) =
      koszulSign k (p+1) • corestrict ((toFull C.ad).arrow.error (auditOriginalGraphLeftBar C c).val
        (auditOriginalGraphRightBar C c).val (spell (frame C.ad) w)) := by
  have hw' : w.deg+(p+1)=n+1 := by omega
  rw [audit_original_prism_lift_diff_read C c w hw, audit_original_graph_native_error_word C c w hw']
  let X := (ordinaryAlgebra b).c.X (n+1)
  let a : X := C.smallArrow.push () () (n+1)
    (c.terms (w.map (left C.smallArrow)) (n:=n+1) (by rw [deg_map,hw']))
  let d : X := c.terms ((w.map C.smallArrow).map (right C.smallArrow)) (n:=n+1)
    (by rw [deg_map,deg_map,hw'])
  let R : X := auditAlongRhs C.smallArrow (auditOriginalPrismAlong C c) w (n:=n+1) hw'
  let D : X := ((Table.single (ordinaryAlgebra b)).hom (C.smallArrow.obj ()) (C.smallArrow.obj ())).d n
    (auditSeamPrism C.smallArrow c.terms w n)
  have hh : D - R = DiagonalWeights.twist (p+1) (a - d) :=
    audit_actual_graph_prism_closed_all_words C.smallArrow c w (m:=n) (by omega)
  change (fullFrame b).encode (n+1) (R - D) =
    koszulSign k (p+1) • (fullFrame b).encode (n+1) (d - a)
  have hs : R - D = koszulSign k (p+1) • (d - a) := by
    calc
      R - D = -(D - R) := (neg_sub _ _).symm
      _ = _ := by rw [hh, DiagonalBar.twist_as_sign (k:=k), ← smul_neg, neg_sub]
  rw [hs,map_smul]

def auditOriginalPrismLiftNormalized (c : Walk.Cycle (glue C.smallArrow) (p+1)) :=
  koszulSign k (p+1) • auditOriginalPrismLift C c

theorem audit_original_prism_normalized_form (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    Form (MatrixBar.g (k:=k) (T:=(∅ : Finset I))) (p-1) (auditOriginalPrismLiftNormalized C c) :=
  (forms k (MatrixBar.g (k:=k) (T:=(∅ : Finset I))) (p-1)).smul_mem
    (koszulSign k (p+1)) (audit_original_prism_lift_form C c)

theorem audit_original_prism_normalized_word (c : Walk.Cycle (glue C.smallArrow) (p+1))
    (w : Walk (Table.single (algebra C.ad)) () ()) (hw : w.deg+((p-1)+1)=n) :
    corestrict ((fullSource b).bar.diff (p-1) (auditOriginalPrismLiftNormalized C c)
      ((toFull C.ad).arrow.f (spell (frame C.ad) w))) =
      corestrict ((toFull C.ad).arrow.error (auditOriginalGraphLeftBar C c).val
        (auditOriginalGraphRightBar C c).val (spell (frame C.ad) w)) := by
  rw [auditOriginalPrismLiftNormalized,map_smul,LinearMap.smul_apply,map_smul,
    audit_original_prism_defect_sign_word C c w hw,smul_smul,Characteristic.sign_square,one_smul]

#print axioms audit_original_prism_defect_sign_word
#print axioms audit_original_prism_normalized_form
#print axioms audit_original_prism_normalized_word
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
