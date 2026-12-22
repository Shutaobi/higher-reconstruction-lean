import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermPsi31
import HigherReconstruction.DiagonalBRTVOriginalLiteralFreeLineKernel31

/-! An arbitrary actual R-linear arrow between these two entry cokernels
comes from one closed literal matrix arrow. That same arrow has the
checked strict ψ fold and the checked K-localization augmentation, with
no replacement of the underlying ordinary map. Choices give the same
literal H⁰ class, not necessarily the same closed matrix. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh
open SYStalk.StalkBounded
open DiagonalClasses (cls_eq)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "ℒ" => (Z2.literal (algebraMap k (P k I)) F).dg

def literalActualCokerArrowLift31 (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) : (ℒ).ZMap Q T 0 :=
  (s.originalLiteralCoker_lift31 a.nonzerodivisor f).choose

theorem literalActualCokerArrowLift31_coker (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    s.onLiteralClosedCoker31 (s.literalActualCokerArrowLift31 a f) = f :=
  (s.originalLiteralCoker_lift31 a.nonzerodivisor f).choose_spec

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

/-- The actual lift of f has exactly the two strict folded blocks
of that same literal x, without choosing an H⁰ representative first. -/
theorem literalActualCokerArrowLift31_fold (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    (twoTermPsiChart31 T).toLinearMap.comp (twoTermPsiMap31 (s.literalActualCokerArrowLift31 a f)) =
      (twoTermLiteralParityMap31 (s.literalActualCokerArrowLift31 a f)).comp
        (twoTermPsiChart31 Q).toLinearMap :=
  twoTermPsiMap31_read_linear (s.literalActualCokerArrowLift31 a f)

/-- The identical strict K-arrow augments to the *given* f after
the actual first K localization, not just to an isomorphic map. -/
theorem literalActualCokerArrowLift31_qAug (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    (KoszulBounded31.q31 F).map (literalKoszulStrictHom31 (s.literalActualCokerArrowLift31 a f)) ≫
      (s.literalKoszulQAugIso31 T a).hom =
      (s.literalKoszulQAugIso31 Q a).hom ≫
        (nativeKoszulDerived31 s).map ((qAc R).map (SYStalk.StalkComplex.morphism f)) := by
  simpa only [literalKoszulCokChainR31,literalActualCokerArrowLift31_coker] using
    s.literalKoszulQAug_naturality31 (s.literalActualCokerArrowLift31 a f) a

theorem literalActualCokerArrowLift31_original_projection (a : Affine F) (S : Singularity k R)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    S.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
      (s.onLiteralClosedCoker31 (s.literalActualCokerArrowLift31 a f)) =
        S.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) f :=
  congrArg (S.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down))
    (s.literalActualCokerArrowLift31_coker a f)

#print axioms literalActualCokerArrowLift31_coker
#print axioms literalActualCokerArrowLift31_uniq_class
#print axioms literalActualCokerArrowLift31_fold
#print axioms literalActualCokerArrowLift31_qAug
#print axioms literalActualCokerArrowLift31_original_projection
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
