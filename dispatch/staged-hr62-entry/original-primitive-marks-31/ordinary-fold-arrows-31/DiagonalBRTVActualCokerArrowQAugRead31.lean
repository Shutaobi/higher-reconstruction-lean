import HigherReconstruction.DiagonalBRTVActualCokerArrowDecomposition31
import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31

/-! The same matrix arrow augments to the given f on the first actual K quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "ℒ" => (Z2.literal (algebraMap k (P k I)) F).dg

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

#print axioms literalActualCokerArrowLift31_qAug
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
