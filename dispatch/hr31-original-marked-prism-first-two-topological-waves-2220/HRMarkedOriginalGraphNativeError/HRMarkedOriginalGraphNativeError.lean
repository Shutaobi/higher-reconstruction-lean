import HigherReconstruction.HRMarkedOriginalStrictJointFits
import HigherReconstruction.HRMarkedNativeRelativeLift
import HigherReconstruction.DiagonalWalkTransfer

/-!
# Original strict native relative error from the same graph cochain

At each reduced original word the right error reads the actual
pushed word in the ordinary restriction; the other term reads
the very same reduced graph restriction and then pushes its
coefficient. No equality between their cohomology classes is
assumed in this encoding.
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
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
  {p n : ℤ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 8100

def auditOriginalGraphLeftBar (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    (source C.ad).bar.cycles p :=
  toBar (frame C.ad) (Walk.Cycle.restrict (left_total C.smallArrow) c)

def auditOriginalGraphRightBar (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    (fullSource b).bar.cycles p :=
  toBar (fullFrame b) (Walk.Cycle.restrict (right_total C.smallArrow) c)

theorem audit_original_graph_native_error_word (c : Walk.Cycle (glue C.smallArrow) (p+1))
    (w : Walk (Table.single (algebra C.ad)) () ()) (hw : w.deg+(p+1)=n) :
    let X := (ordinaryAlgebra b).c.X n
    let a : X := C.smallArrow.push () () n (c.terms (w.map (left C.smallArrow)) (n:=n)
      (by rw [deg_map,hw]))
    let d : X := c.terms ((w.map C.smallArrow).map (right C.smallArrow)) (n:=n)
      (by rw [deg_map,deg_map,hw])
    corestrict ((toFull C.ad).arrow.error (auditOriginalGraphLeftBar C c).val
      (auditOriginalGraphRightBar C c).val (spell (frame C.ad) w)) =
      (fullFrame b).encode n (d-a) := by
  let aW := Walk.Cycle.restrict (left_total C.smallArrow) c
  let bW := Walk.Cycle.restrict (right_total C.smallArrow) c
  let wB := w.map C.smallArrow
  have hB : wB.deg+(p+1)=n := by dsimp only [wB]; rw [deg_map,hw]
  have L := toBar_reads (frame C.ad) aW w hw
  change (frame C.ad).encode n (aW.terms w hw) =
    corestrict ((toBar (frame C.ad) aW).val (spell (frame C.ad) w)) at L
  have R := toBar_reads (fullFrame b) bW wB hB
  change (fullFrame b).encode n (bW.terms wB hB) =
    corestrict ((toBar (fullFrame b) bW).val (spell (fullFrame b) wB)) at R
  have HL : aW.terms w hw = c.terms (w.map (left C.smallArrow)) (n:=n) (by rw [deg_map,hw]) :=
    Walk.Cycle.restrict_eq (left_total C.smallArrow) c w hw
  have HR : bW.terms wB hB =
      c.terms (wB.map (right C.smallArrow)) (n:=n) (by rw [deg_map,hB]) :=
    Walk.Cycle.restrict_eq (right_total C.smallArrow) c wB hB
  dsimp only
  rw [BarArrow.error_apply,map_sub,map_sub,← audit_original_small_arrow_spell C w]
  change corestrict ((toBar (fullFrame b) bW).val (spell (fullFrame b) wB)) -
      corestrict (BarTriangular.diagonal (toFull C.ad).f
        ((toBar (frame C.ad) aW).val (spell (frame C.ad) w))) = _
  rw [← R]
  rw [show corestrict (BarTriangular.diagonal (toFull C.ad).f
      ((toBar (frame C.ad) aW).val (spell (frame C.ad) w))) =
      (toFull C.ad).f (corestrict ((toBar (frame C.ad) aW).val (spell (frame C.ad) w))) from
      LinearMap.congr_fun (corestrict_diagonal (toFull C.ad).f) _]
  rw [← L,full_encode C.ad,HL,HR]
  rfl

#print axioms audit_original_graph_native_error_word
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
