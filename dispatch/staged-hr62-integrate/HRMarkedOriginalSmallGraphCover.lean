import HigherReconstruction.HRMarkedOriginalStrictJointFits
import HigherReconstruction.HRMarkedStrictPairGraphLift

/-!
# Actual graph restrictions cover both original native ends

The reduced cycle is covered literally. On the ordinary side the
chosen representative may be repaired by the established BarArrow,
but the native class is exactly the requested one. This is a
one-sided covering statement, not injectivity or a comparison to
P₀, nor does it identify an arbitrary auxiliary map.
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
set_option maxHeartbeats 3800000
set_option maxRecDepth 7800

private theorem auditOriginalSmallArrowInj :
    ∀ (a b : Unit) (q : ℤ), Function.Injective (C.smallArrow.push a b q) := by
  intro x y q
  cases x
  cases y
  exact incl_inj C.ad q

theorem audit_original_small_graph_cover_left {p : ℤ}
    (c : Walk.Cycle (Table.single (algebra C.ad)) (p+1)) :
    ∃ g : Walk.Cycle (glue C.smallArrow) (p+1),
      Walk.Cycle.restrict (left_total C.smallArrow) g = c ∧
      (fullSource b).bar.cls p
          (toBar (fullFrame b) (Walk.Cycle.restrict (right_total C.smallArrow) g)) =
        (comparison C.ad).equiv p ((source C.ad).bar.cls p (toBar (frame C.ad) c)) := by
  obtain ⟨d, Hd, Hcls⟩ := audit_original_strict_pair_cover_left C (p:=p) c
  let g := auditStrictPairGraphCycle C.smallArrow (auditOriginalSmallArrowInj C) c d Hd
  refine ⟨g,audit_strict_pair_graph_lift_left C.smallArrow
    (auditOriginalSmallArrowInj C) c d Hd,?_⟩
  have E : Walk.Cycle.restrict (right_total C.smallArrow) g = d :=
    audit_strict_pair_graph_lift_right C.smallArrow (auditOriginalSmallArrowInj C) c d Hd
  rw [E]
  exact Hcls.symm

theorem audit_original_small_graph_cover_right_cycle {p : ℤ}
    (d : Walk.Cycle (Table.single (ordinaryAlgebra b)) (p+1)) :
    ∃ g : Walk.Cycle (glue C.smallArrow) (p+1),
      (fullSource b).bar.cls p
          (toBar (fullFrame b) (Walk.Cycle.restrict (right_total C.smallArrow) g)) =
        (fullSource b).bar.cls p (toBar (fullFrame b) d) := by
  obtain ⟨c,e,He,Hcls⟩ := audit_original_strict_pair_cover_right C (p:=p) d
  let g := auditStrictPairGraphCycle C.smallArrow (auditOriginalSmallArrowInj C) c e He
  refine ⟨g,?_⟩
  have E : Walk.Cycle.restrict (right_total C.smallArrow) g = e :=
    audit_strict_pair_graph_lift_right C.smallArrow (auditOriginalSmallArrowInj C) c e He
  rw [E]
  exact Hcls

theorem audit_original_small_graph_cover_right_class (p : ℤ) :
    Function.Surjective
      (fun (g : Walk.Cycle (glue C.smallArrow) (p+1)) =>
        (fullSource b).bar.cls p
          (toBar (fullFrame b) (Walk.Cycle.restrict (right_total C.smallArrow) g))) := by
  intro h
  obtain ⟨z, hz⟩ := (fullSource b).bar.cls_surjective p h
  let d := toWalk (fullFrame b) z
  obtain ⟨g,Hg⟩ := audit_original_small_graph_cover_right_cycle C (p:=p) d
  have hd : toBar (fullFrame b) d=z := (cycles (fullFrame b) p).right_inv z
  exact ⟨g,Hg.trans ((congrArg ((fullSource b).bar.cls p) hd).trans hz)⟩

#print axioms auditOriginalSmallArrowInj
#print axioms audit_original_small_graph_cover_left
#print axioms audit_original_small_graph_cover_right_cycle
#print axioms audit_original_small_graph_cover_right_class
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
