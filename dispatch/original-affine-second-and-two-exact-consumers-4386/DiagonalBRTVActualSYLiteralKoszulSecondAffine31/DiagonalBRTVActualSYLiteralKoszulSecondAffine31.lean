import HigherReconstruction.DiagonalBRTVActualKoszulDerivedAffine31
import HigherReconstruction.DiagonalBRTVActualSYLiteralKoszulSecond31

/-! Instantiate the original two-term closed-map readback using the
actual internal R to K comparison at this same affine Cartier chart.
No arbitrary first-derived comparison or new SY functor is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

local notation "S" => actualSYReferenceSingularity31 k (R:=R)
private abbrev canonicalAffineLiteralKTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

def nativeKSecondToActualSY_affine31 :
    s.nativeKoszulSecondDerived31 ⥤ Table.OriginalHZeroObj31 (S).model.dg :=
  nativeKSecondToActualSY31 k s (s.nativeKoszulDerived_isEquivalence_affine31 a)

def literalKSecondActualSYAugIso_affine31 (Q : Z2.Label F) :
    (nativeKSecondToActualSY_affine31 k s a).obj (s.literalSecondK31 Q) ≅
      (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨Q⟩ :=
  literalKSecondActualSYAugIso31 k s (s.nativeKoszulDerived_isEquivalence_affine31 a) Q a

def literalKSecondActualSYClosedMap_affine31 {Q T : Z2.Label F}
    (x : (canonicalAffineLiteralKTable31 k F).ZMap Q T 0) :
    (nativeKSecondToActualSY_affine31 k s a).obj (s.literalSecondK31 Q) ⟶
      (nativeKSecondToActualSY_affine31 k s a).obj (s.literalSecondK31 T) :=
  literalKSecondActualSYClosedMap31 k s (s.nativeKoszulDerived_isEquivalence_affine31 a) x

theorem literalKSecondActualSYAug_naturality_affine31 {Q T : Z2.Label F}
    (x : (canonicalAffineLiteralKTable31 k F).ZMap Q T 0) :
    actualArrowSquare31 (D:=Table.OriginalHZeroObj31 (S).model.dg)
      (literalKSecondActualSYClosedMap_affine31 k s a x)
      (literalKSecondActualSYAugIso_affine31 k s a Q).hom
      (literalKSecondActualSYAugIso_affine31 k s a T).hom
      (typedLiteralSYCokerMap31 k s x) :=
  literalKSecondActualSYAug_naturality31 k s (s.nativeKoszulDerived_isEquivalence_affine31 a) a x

#print axioms nativeKSecondToActualSY_affine31
#print axioms literalKSecondActualSYAugIso_affine31
#print axioms literalKSecondActualSYClosedMap_affine31
#print axioms literalKSecondActualSYAug_naturality_affine31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
