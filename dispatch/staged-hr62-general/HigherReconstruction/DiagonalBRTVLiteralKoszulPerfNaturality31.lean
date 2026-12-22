import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31
import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31

/-! The full literal coker augmentation square stays natural after the
genuine second K-localization for every closed literal arrow. The lower
row is the actual R-stalk map under native qAc and qPerf; no arbitrary G. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh CategoryTheory
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {Q T : Z2.Label F}
variable (s : Fibre k R F)
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev literalKoszulPerfAugIso31 (Q : Z2.Label F) (a : Affine F) :=
  (qKoszulPerf31 s).mapIso (literalKoszulQAugIso31 s Q a)

abbrev literalKoszulCokPerfArrow31 :=
  (nativeKoszulAfterPerf31 s).map ((qPerf31 R).map ((qAc R).map
    (literalKoszulCokChainR31 s x)))

theorem literalKoszulCokPerfArrow_read31 :
    literalKoszulCokPerfArrow31 s x =
      (qKoszulPerf31 s).map ((nativeKoszulDerived31 s).map ((qAc R).map (literalKoszulCokChainR31 s x))) :=
  qPerf_lift_map31 (nativeKoszulDerived31 s ⋙ qKoszulPerf31 s)
    (qKoszulPerf_inverts_native31 s) ((qAc R).map (literalKoszulCokChainR31 s x))

theorem literalKoszulPerfAug_naturality31 (a : Affine F) :
    (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x)) ≫
      (literalKoszulPerfAugIso31 s T a).hom =
    (literalKoszulPerfAugIso31 s Q a).hom ≫ literalKoszulCokPerfArrow31 s x := by
  change (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x)) ≫
      (qKoszulPerf31 s).map (literalKoszulQAugIso31 s T a).hom =
    (qKoszulPerf31 s).map (literalKoszulQAugIso31 s Q a).hom ≫ literalKoszulCokPerfArrow31 s x
  rw [literalKoszulCokPerfArrow_read31 s x,← Functor.map_comp,← Functor.map_comp,
    literalKoszulQAug_naturality31 s x a]

theorem literalKoszulPerfAug_conjugation31 (a : Affine F) :
    (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x)) =
      (literalKoszulPerfAugIso31 s Q a).hom ≫ literalKoszulCokPerfArrow31 s x ≫
        (literalKoszulPerfAugIso31 s T a).inv := by
  calc
    _ = ((qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x)) ≫
        (literalKoszulPerfAugIso31 s T a).hom) ≫ (literalKoszulPerfAugIso31 s T a).inv := by
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
    _ = _ := by rw [literalKoszulPerfAug_naturality31,Category.assoc]

#print axioms literalKoszulCokPerfArrow_read31
#print axioms literalKoszulPerfAug_naturality31
#print axioms literalKoszulPerfAug_conjugation31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
