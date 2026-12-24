import HigherReconstruction.PaperJoins.Sec033ActualMarkedUpperHomotopySpan
import HigherReconstruction.PaperJoins.Sec033ActualRawSplitMarkedZigzagToNativeModels
import HigherReconstruction.PaperJoins.Sec031OriginalRawAnyLocalPrimitiveSameCanonicalCorner
import HigherReconstruction.DiagonalKSSpan

/-! The very same graded KS comparison between actual primitive
homotopy summands, with the original lifted mutually inverse classes,
now yields a strict Laurent-marked zigzag. Original unmarked
Through.comparison is not used as a period oracle. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts)
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V : Probe A p} {k : Type v} [Field k] (φ : k→+* A)
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

theorem Through.markedComparison33 {B : Type*} [Fintype B] (a : Through U V B)
    [IsLocalRing (H0 (endDG U))] [IsLocalRing (H0 (endDG V))] :
    ActualPeriodMarkedZigzag33
      (⟨Endk φ U,literalProbePeriodicDG33 φ U⟩:ActualPeriodMarkedObject33 k)
      (⟨Endk φ V,literalProbePeriodicDG33 φ V⟩:ActualPeriodMarkedObject33 k) := by
  obtain ⟨i,j,e,x,y,h,h'⟩ := a.unique
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [comp_cls,ident,cls_eq] at h h'
  exact literalUpperMarkedPrimitiveEnd33 φ e x.val y.val x.property y.property h h'

#print axioms Through.markedComparison33
end HigherReconstruction.PointRecovery.KS

namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open PointRecovery PointRecovery.Morita
open DiagonalPowerBoxes DiagonalMixed
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
  (A : Split k I J)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

theorem originalRawLocalPrimitiveMarkedEndComparison33
    (U : Probe (R k I) (curvature A.potential))
    (r : (PointRecovery.Morita.pair (algebraMap k (R k I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).Split false true)
    (hU : IsLocalRing (H0 (Endk (algebraMap k (R k I)) U))) :
    ActualPeriodMarkedZigzag33
      (⟨Endk (algebraMap k (R k I)) U,
        literalProbePeriodicDG33 (algebraMap k (R k I)) U⟩:ActualPeriodMarkedObject33 k)
      A.originalRawMarkedPrimitive33 := by
  let φ := algebraMap k (R k I)
  let V := A.originalRawColumnsBlocks31.primitive A.originalRawColumnsSplit31
  change ActualPeriodMarkedZigzag33
    (⟨Endk φ U,literalProbePeriodicDG33 φ U⟩:ActualPeriodMarkedObject33 k)
    (⟨Endk φ V,literalProbePeriodicDG33 φ V⟩:ActualPeriodMarkedObject33 k)
  letI : IsLocalRing (H0 (Endk φ U)) := hU
  haveI : IsLocalRing (H0 (Characteristic.Upper.endDG U)) := Corner.via_local (KS.localIso φ U)
  haveI : IsLocalRing (H0 (Endk φ V)) :=
    PointRecovery.Morita.primitive_local A.originalRawColumnsBlocks31 A.originalRawColumnsSplit31
      A.originalRawColumnsAdapted31 A.originalRawColumnsNormal31 A.originalRawColumnsOrigin31
  haveI : IsLocalRing (H0 (Characteristic.Upper.endDG V)) := Corner.via_local (KS.localIso φ V)
  obtain ⟨a⟩ := PointRecovery.Morita.through φ r
  obtain ⟨_,_,⟨b⟩⟩ := KS.through_retract
    (A.originalRawColumnsBlocks31.generated A.originalRawColumnsSplit31)
  exact (a.trans b).markedComparison33 φ

#print axioms originalRawLocalPrimitiveMarkedEndComparison33
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
