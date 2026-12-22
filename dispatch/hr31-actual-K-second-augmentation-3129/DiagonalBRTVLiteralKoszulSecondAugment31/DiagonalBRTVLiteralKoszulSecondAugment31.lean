import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31

/-! Read the actual two-term strict K-object and its closed matrix
arrow in the second localization using its own canonical augmentation
to the literal ordinary cokernel stalk. This is the inverse-to-fold
comparison on the specific actual diagrams, not an assumed equality
with a target S or a chosen Orlov functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxRecDepth 4300

abbrev literalSecondK31 (Q : Z2.Label F) : nativeKoszulSecondDerived31 s :=
  (qKoszulPerf31 s).obj ((KoszulBounded31.q31 F).obj (literalKoszulObj31 Q))

abbrev literalCokerSecondR31 (Q : Z2.Label F) : SecondDerived31 R :=
  (qPerf31 R).obj ((qAc R).obj (object (s.entryCok Q.down)))

def literalKSecondAugIso31 (Q : Z2.Label F) (a : Affine F) :
    literalSecondK31 s Q ≅ (nativeKoszulAfterPerf31 s).obj (literalCokerSecondR31 s Q) :=
  (qKoszulPerf31 s).mapIso (literalKoszulQAugIso31 s Q a)

theorem literalKSecondAug_hom31 (Q : Z2.Label F) (a : Affine F) :
    (literalKSecondAugIso31 s Q a).hom =
      (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictAug31 s Q)) := rfl

omit [Fintype I] in
theorem literalKSecondAug_naturality31 (a : Affine F)
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x)) ≫
        (literalKSecondAugIso31 s T a).hom =
      (literalKSecondAugIso31 s Q a).hom ≫
        (nativeKoszulAfterPerf31 s).map
          ((qPerf31 R).map ((qAc R).map (literalKoszulCokChainR31 s x))) := by
  change _ ≫ (qKoszulPerf31 s).map (literalKoszulQAugIso31 s T a).hom =
    (qKoszulPerf31 s).map (literalKoszulQAugIso31 s Q a).hom ≫ _
  rw [nativeKoszulAfterPerf_map31 s, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (qKoszulPerf31 s).map
  rw [← nativeKoszulDerived_map31 s]
  exact literalKoszulQAug_naturality31 s x a

#print axioms literalKSecondAugIso31
#print axioms literalKSecondAug_hom31
#print axioms literalKSecondAug_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
