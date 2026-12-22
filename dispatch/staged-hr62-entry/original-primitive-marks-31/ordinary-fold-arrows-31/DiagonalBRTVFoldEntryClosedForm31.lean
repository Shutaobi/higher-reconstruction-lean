import HigherReconstruction.DiagonalBRTVFoldClosedCokerArrow31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
import HigherReconstruction.DiagonalBRTVEntryModel

/-! Read the very same closed raw arrow in the actual BRTV matrix chart.
The statement compares the entry embedding already in the project,
rather than choosing another matrix representative. -/
noncomputable section

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open PointRecovery PointRecovery.Morita Characteristic.Upper
open DiagonalClasses (onCycles)

universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {X Y : Probe (P k I) (curvature F)}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- Transport of closed arrows by the actual pre-existing entry embedding. -/
def foldEntryClosed31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap
      (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y)) 0 :=
  onCycles
    ((Z2.entryMap (algebraMap k (P k I)) F).arrow.f X Y) 0
    ⟨f, hf⟩

theorem foldEntryClosed31_matrix (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    Z2.raw (algebraMap k (P k I))
      (q:=ULift.up (Z2.fold X)) (r:=ULift.up (Z2.fold Y)) (n:=0)
      (foldEntryClosed31 f hf).val = Z2.matrix f := by
  change Z2.matrix (Z2.replaceAr X Y 0 f) = Z2.matrix f
  exact Z2.change_read f

theorem foldEntryClosed31_even (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0)
    (z : X.obj.part 0) :
    Z2.selectIso Y 0 (Fold.closedArPart31 f 0 z) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) (foldEntryClosed31 f hf).val 0
        (Z2.selectIso X 0 z) := by
  apply Subtype.ext
  change Z2.coord Y (f.val z.val) =
    (Z2.raw (algebraMap k (P k I))
      (q:=ULift.up (Z2.fold X)) (r:=ULift.up (Z2.fold Y)) (n:=0)
      (foldEntryClosed31 f hf).val).mulVec (Z2.coord X z.val)
  rw [foldEntryClosed31_matrix f hf]
  exact Z2.action f z.val

#print axioms foldEntryClosed31
#print axioms foldEntryClosed31_matrix
#print axioms foldEntryClosed31_even
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
