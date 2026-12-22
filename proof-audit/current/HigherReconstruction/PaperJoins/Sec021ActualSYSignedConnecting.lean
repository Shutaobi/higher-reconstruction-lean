import HigherReconstruction.DiagonalBRTVLiteralConePositiveProjection31
import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerProj31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
open DiagonalClasses (cls)

universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D * g = g * Q.D)

set_option maxRecDepth 6500
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

/-- In the actual reference singularity, read the native degree-one
connecting class after its named signed suspension and the *original*
suspended cokernel comparison. The result is the coherent map of the
positive projection on the whole cone cokernel, not just its free corner. -/
theorem actualSYReference_signedConeConnecting_onCoker21 (a : Affine F) :
    (actualSYReferenceSingularity31 k (R:=R)).model.dg.comp (zero_add (0 : ℤ))
      ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=s.entryCok (Factor.literalSuspendFactor31 Q))
        (N:=s.literalShiftCokCoh31 Q) (Fibre.literalSuspendCokerR31 s Q).toLinearMap)
      (actualSYReferenceLiteralCokerHom31 k s
        ((Z2.literal (algebraMap k (P k I)) F).dg.comp literalSignedSuspensionPostDegree31
          (cls ((Z2.literal (algebraMap k (P k I)) F).dg.hom (ULift.up Q : Z2.Label F) (ULift.up (Factor.literalSuspendFactor31 Q) : Z2.Label F)) (-1) (literalSuspendFromIdentityCycle21 (algebraMap k (P k I)) Q))
          (actualNativeTestConnectingClass31 (literalConeTest31 (algebraMap k (P k I)) Q T h hg)
            (literalConeTest_represents31 (algebraMap k (P k I)) Q T h hg)))) =
    (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=s.entryCok (Factor.literalConeFactor31 Q T g h hg)) (N:=s.literalShiftCokCoh31 Q)
      (Fibre.literalConeCokerProjR31 s Q T h hg) := by
  let z := literalConeShiftProj31 (algebraMap k (P k I)) Q T h hg
  have hn :
      (Z2.literal (algebraMap k (P k I)) F).dg.comp literalSignedSuspensionPostDegree31
        (cls ((Z2.literal (algebraMap k (P k I)) F).dg.hom (ULift.up Q : Z2.Label F) (ULift.up (Factor.literalSuspendFactor31 Q) : Z2.Label F)) (-1) (literalSuspendFromIdentityCycle21 (algebraMap k (P k I)) Q))
        (actualNativeTestConnectingClass31 (literalConeTest31 (algebraMap k (P k I)) Q T h hg)
          (literalConeTest_represents31 (algebraMap k (P k I)) Q T h hg)) = Table.degreeZero z :=
    literalConeShiftProj_connectingClass31 (algebraMap k (P k I)) Q T h hg
  rw [hn, actualSYReferenceLiteralCokerHom_cls31 k s a z]
  refine ((actualSYReferenceSingularity31 k (R:=R)).coh.mul (M:=s.entryCok (Factor.literalConeFactor31 Q T g h hg))
    (N:=s.entryCok (Factor.literalSuspendFactor31 Q)) (T:=s.literalShiftCokCoh31 Q)
    (s.onLiteralClosedCoker31 z) (Fibre.literalSuspendCokerR31 s Q).toLinearMap).symm.trans ?_
  apply congrArg ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=s.entryCok (Factor.literalConeFactor31 Q T g h hg)) (N:=s.literalShiftCokCoh31 Q))
  apply LinearMap.ext
  intro x
  exact Fibre.literalConeShiftProj_onCoker31 s Q T h hg x

#print axioms actualSYReference_signedConeConnecting_onCoker21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
