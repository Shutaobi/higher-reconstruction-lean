import HigherReconstruction.DiagonalSignedCoordinates
import HigherReconstruction.DiagonalGraphSmall
import HigherReconstruction.DiagonalStrictFull

/-!
# Strictly matching signed cochain pairs on the actual matrix leg

The native BarArrow for the actual strict inclusion C.smallArrow
maps each original homogeneous word by the literal F.push on
letters. Thus native Joint reads as an exact Fits for the two
actual signed Walk representatives. Native extend and repair now
supply such pairs on both sides. This does not yet extend a pair
across the mixed paths of the triangular graph.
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
open DiagonalBar.Paint.Signed Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 3000000
set_option maxRecDepth 7100

theorem audit_original_small_arrow_spell {x y : Unit}
    (w : Walk (Table.single (algebra C.ad)) x y) :
    spell (fullFrame b) (w.map C.smallArrow) =
      (toFull C.ad).arrow.f (spell (frame C.ad) w) := by
  induction w with
  | nil =>
    rw [map_nil,spell_nil,spell_nil]
    exact (toFull C.ad).arrow.unit.symm
  | @cons i j p a w ih =>
    rw [map_cons,spell_cons,spell_cons]
    change BarTriangular.letter ((fullFrame b).encode p ((incl C.ad).f.app p a)) *
        spell (fullFrame b) (w.map C.smallArrow) =
      BarTriangular.diagonal (toFull C.ad).f (BarTriangular.letter ((frame C.ad).encode p a)*spell (frame C.ad) w)
    rw [map_mul,BarTriangular.diagonal_letter,full_encode C.ad,ih]
    all_goals rfl

theorem audit_original_native_joint_fits {p : ℤ}
    (a : (source C.ad).bar.cycles p) (d : (fullSource b).bar.cycles p)
    (h : (toFull C.ad).arrow.Joint a.val d.val) :
    Fits C.smallArrow (toWalk (frame C.ad) a).terms (toWalk (fullFrame b) d).terms := by
  intro x y n w hw
  have hW : (w.map C.smallArrow).deg+(p+1)=n := by rw [deg_map,hw]
  apply (fullFrame b).injective
  change (fullFrame b).encode n ((incl C.ad).f.app n ((toWalk (frame C.ad) a).terms w hw)) =
    (fullFrame b).encode n ((toWalk (fullFrame b) d).terms (w.map C.smallArrow) hW)
  rw [← full_encode C.ad,
    (toWalk_reads (frame C.ad) a) w hw, (toWalk_reads (fullFrame b) d) (w.map C.smallArrow) hW,
    audit_original_small_arrow_spell C w]
  change (toFull C.ad).f (corestrict (a.val (spell (frame C.ad) w))) =
    corestrict (d.val ((toFull C.ad).arrow.f (spell (frame C.ad) w)))
  rw [h (spell (frame C.ad) w)]
  exact (LinearMap.congr_fun (corestrict_diagonal (toFull C.ad).f) _).symm

theorem audit_original_strict_pair_cover_left {p : ℤ}
    (c : Walk.Cycle (Table.single (algebra C.ad)) (p+1)) :
    ∃ d : Walk.Cycle (Table.single (ordinaryAlgebra b)) (p+1),
      Fits C.smallArrow c.terms d.terms ∧
      (comparison C.ad).equiv p ((source C.ad).bar.cls p (toBar (frame C.ad) c)) =
        (fullSource b).bar.cls p (toBar (fullFrame b) d) := by
  let a := toBar (frame C.ad) c
  obtain ⟨z,j⟩ := (toFull C.ad).arrow.cycle_extend
    (comparison C.ad).extend (comparison C.ad).vertical a
  refine ⟨toWalk (fullFrame b) z,?_,?_⟩
  · have E : toWalk (frame C.ad) a=c := (cycles (frame C.ad) p).left_inv c
    rw [← E]
    intro x y n w h
    exact audit_original_native_joint_fits C a z j w h
  · rw [show toBar (fullFrame b) (toWalk (fullFrame b) z)=z from (cycles (fullFrame b) p).right_inv z]
    exact (comparison C.ad).spec j

theorem audit_original_strict_pair_cover_right {p : ℤ}
    (d : Walk.Cycle (Table.single (ordinaryAlgebra b)) (p+1)) :
    ∃ (c : Walk.Cycle (Table.single (algebra C.ad)) (p+1))
      (e : Walk.Cycle (Table.single (ordinaryAlgebra b)) (p+1)),
      Fits C.smallArrow c.terms e.terms ∧
      (fullSource b).bar.cls p (toBar (fullFrame b) e) =
        (fullSource b).bar.cls p (toBar (fullFrame b) d) := by
  obtain ⟨a,z,j,hz⟩ := (toFull C.ad).arrow.cycle_repair
    (comparison C.ad).inj (comparison C.ad).repair (toBar (fullFrame b) d)
  refine ⟨toWalk (frame C.ad) a,toWalk (fullFrame b) z,?_,?_⟩
  · intro x y n w h
    exact audit_original_native_joint_fits C a z j w h
  · rw [show toBar (fullFrame b) (toWalk (fullFrame b) z)=z from (cycles (fullFrame b) p).right_inv z]
    exact hz

#print axioms audit_original_small_arrow_spell
#print axioms audit_original_native_joint_fits
#print axioms audit_original_strict_pair_cover_left
#print axioms audit_original_strict_pair_cover_right
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
