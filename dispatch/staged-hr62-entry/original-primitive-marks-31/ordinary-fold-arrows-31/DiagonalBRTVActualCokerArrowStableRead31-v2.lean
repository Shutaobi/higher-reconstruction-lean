import HigherReconstruction.DiagonalBRTVActualCokerArrowDecomposition31
import HigherReconstruction.DiagonalBRTVOriginalLiteralFreeLineKernel31

/-! The same exact lift realizes a unique literal H⁰ class and reads back to the original S projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cls_eq)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
private abbrev actualCokerStableTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => actualCokerStableTable31 F

theorem literalActualCokerArrowLift31_uniq_class (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (x : (ℒ).ZMap Q T 0) (hx : s.onLiteralClosedCoker31 x = f) :
    Table.degreeZero x = Table.degreeZero (s.literalActualCokerArrowLift31 a f) := by
  let y := s.literalActualCokerArrowLift31 a f
  have hy : s.onLiteralClosedCoker31 y = f := s.literalActualCokerArrowLift31_coker a f
  have hxy : s.onLiteralClosedCoker31 (x-y) = 0 := by
    rw [s.onLiteralClosedCoker_sub31,hx,hy,sub_self]
  have hz := s.originalLiteralZeroCoker_boundary31 (x-y) a.nonzerodivisor hxy
  exact ((cls_eq x y).trans
    (DiagonalEnriched.boundary_at (D:=(ℒ).hom Q T) (n:=(-1:ℤ)) (x.val-y.val))).mpr hz

theorem literalActualCokerArrowLift31_original_projection (a : Affine F) (S : Singularity k R)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    S.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
      (s.onLiteralClosedCoker31 (s.literalActualCokerArrowLift31 a f)) =
        S.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) f :=
  congrArg (S.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down))
    (s.literalActualCokerArrowLift31_coker a f)

#print axioms literalActualCokerArrowLift31_uniq_class
#print axioms literalActualCokerArrowLift31_original_projection
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
