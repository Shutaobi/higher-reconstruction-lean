import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31
import HigherReconstruction.DiagonalBRTVLiteralKoszulAugNaturality31
import HigherReconstruction.DiagonalBRTVLiteralKoszulAugQuasi31

/-! The actual literal closed arrow is conjugate to its original ordinary
cokernel map in the genuine first K-localization. This makes no claim
about the separately chosen old marked target S or about a dg equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh CategoryTheory
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {Q T : Z2.Label F}
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def literalKoszulObj31 (Q : Z2.Label F) : KoszulBounded31 F :=
  ⟨literalKoszulComplex31 Q,literalKoszulModule31 Q⟩

def literalKoszulStrictHom31 (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    literalKoszulObj31 Q ⟶ literalKoszulObj31 T :=
  ⟨literalKoszulChain31 x,by
    intro i z
    exact congrArg (fun g : Homogeneous (literalKoszulComplex31 Q)
      (literalKoszulComplex31 T) (-1) => g i z) (literalKoszulMap_commutesH31 x)⟩

namespace Fibre
variable (s : Fibre k R F)
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)

def literalKoszulStrictAug31 (Q : Z2.Label F) :
    literalKoszulObj31 Q ⟶ nativeKoszulObj31 s (object (s.entryCok Q.down)) :=
  ⟨literalKoszulAugChain31 s Q,by
    intro i z
    exact congrArg (fun g : Homogeneous (literalKoszulComplex31 Q)
      (literalKoszulCokStalk31 s Q) (-1) => g i z) (literalKoszulAugCommutesH31 s Q)⟩

abbrev literalKoszulCokChainR31 :
    object (s.entryCok Q.down) ⟶ object (s.entryCok T.down) :=
  SYStalk.StalkComplex.morphism (s.onLiteralClosedCoker31 x)

omit [Fintype I] in
theorem literalKoszulStrictAug_naturality31 :
    literalKoszulStrictHom31 x ≫ literalKoszulStrictAug31 s T =
      literalKoszulStrictAug31 s Q ≫ nativeKoszulHom31 s (literalKoszulCokChainR31 s x) :=
  KoszulBounded31.hom_ext31 fun i z => literalKoszulAugNaturality31 s x i z

def literalKoszulQAugIso31 (Q : Z2.Label F) (a : Affine F) :
    (KoszulBounded31.q31 F).obj (literalKoszulObj31 Q) ≅
      (KoszulBounded31.q31 F).obj (nativeKoszulObj31 s (object (s.entryCok Q.down))) := by
  letI : IsIso ((KoszulBounded31.q31 F).map (literalKoszulStrictAug31 s Q)) :=
    KoszulBounded31.q31_inverts (literalKoszulStrictAug31 s Q) (literalKoszulAugQuasi31 s Q a)
  exact asIso ((KoszulBounded31.q31 F).map (literalKoszulStrictAug31 s Q))

theorem literalKoszulQAug_hom31 (Q : Z2.Label F) (a : Affine F) :
    (literalKoszulQAugIso31 s Q a).hom =
      (KoszulBounded31.q31 F).map (literalKoszulStrictAug31 s Q) := rfl

theorem literalKoszulQAug_naturality31 (a : Affine F) :
    (KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x) ≫ (literalKoszulQAugIso31 s T a).hom =
      (literalKoszulQAugIso31 s Q a).hom ≫
        (nativeKoszulDerived31 s).map ((qAc R).map (literalKoszulCokChainR31 s x)) := by
  rw [literalKoszulQAug_hom31 s T a,literalKoszulQAug_hom31 s Q a,nativeKoszulDerived_map31]
  rw [← Functor.map_comp,← Functor.map_comp,literalKoszulStrictAug_naturality31]

theorem literalKoszulQAug_conjugation31 (a : Affine F) :
    (KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x) =
      (literalKoszulQAugIso31 s Q a).hom ≫
        (nativeKoszulDerived31 s).map ((qAc R).map (literalKoszulCokChainR31 s x)) ≫
        (literalKoszulQAugIso31 s T a).inv := by
  calc
    _ = ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x) ≫
        (literalKoszulQAugIso31 s T a).hom) ≫ (literalKoszulQAugIso31 s T a).inv := by
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
    _ = _ := by rw [literalKoszulQAug_naturality31,Category.assoc]

#print axioms literalKoszulStrictHom31
#print axioms literalKoszulStrictAug31
#print axioms literalKoszulStrictAug_naturality31
#print axioms literalKoszulQAugIso31
#print axioms literalKoszulQAug_naturality31
#print axioms literalKoszulQAug_conjugation31
end Fibre
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
