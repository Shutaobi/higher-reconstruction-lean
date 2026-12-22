import HigherReconstruction.DiagonalBRTVActualPresentedInverseData31
import HigherReconstruction.DiagonalBRTVActualSYLiteralKoszulSecond31
import HigherReconstruction.DiagonalBRTVActualSYBRTVInverseCokerLaw31

/-! The BRTV inverse law on the whole canonical H⁰ coker is not an
independent hypothesis if the genuine ψ has the literal two-term
d+h readback. The augmentation naturality in actual SY is already
checked (3329); every literal H⁰ arrow has a closed representative.
The certificate below refers only to the actual native K second
projection of those two-term objects and closed maps, and never to
naturality of the desired composite with Σ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
open DiagonalClasses (exacts)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

private abbrev brtvTwoTermLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => brtvTwoTermLiteralTable31 k F

variable (hFirst : (s.nativeKoszulDerived31).IsEquivalence)
variable (ψ : actualSYBRTVInverseDGRoute31 k F R)

structure ActualSYBRTVTwoTermFoldRead31 where
  iso (Q : Z2.Label F) :
    ψ.originalHZeroEquiv31.functor.obj
      ((nativeKSecondToActualSY31 k s hFirst).obj (s.literalSecondK31 Q)) ≅
      (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ))
  read {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31
      (ψ.originalHZeroEquiv31.functor.map (literalKSecondActualSYClosedMap31 k s hFirst x))
      (iso Q).hom (iso T).hom
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

variable (witness : ActualSYBRTVTwoTermFoldRead31 k s hFirst ψ)

def actualSYBRTVTwoTermPresentedInverse31 :
    ActualPresentedInverseData31 (actualSYReferenceLiteralCokerFunctor31 k s a)
      ψ.originalHZeroEquiv31.functor where
  Rep Q T := (ℒ).ZMap Q.val T.val 0
  cls x := Table.degreeZero x
  surj Q T := (exacts ((ℒ).hom Q.val T.val) 0).mkQ_surjective
  mid Q := (nativeKSecondToActualSY31 k s hFirst).obj (s.literalSecondK31 Q.val)
  step x := literalKSecondActualSYClosedMap31 k s hFirst x
  aug Q := literalKSecondActualSYAugIso31 k s hFirst Q.val a
  fold Q := witness.iso Q.val
  augSq x := literalKSecondActualSYAug_naturality31 k s hFirst a x
  foldSq x := witness.read x

def actualSYBRTVInverseCokerLawFromTwoTermRead31 :
    actualSYBRTVInverseCokerLaw31 k s a ψ :=
  (actualSYBRTVTwoTermPresentedInverse31 k s a hFirst ψ witness).inverseLaw

#print axioms ActualSYBRTVTwoTermFoldRead31
#print axioms actualSYBRTVTwoTermPresentedInverse31
#print axioms actualSYBRTVInverseCokerLawFromTwoTermRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
