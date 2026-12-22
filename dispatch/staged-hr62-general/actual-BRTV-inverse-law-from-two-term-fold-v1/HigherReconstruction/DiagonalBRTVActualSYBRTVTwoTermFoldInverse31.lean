import HigherReconstruction.DiagonalBRTVActualArrowSquareMate31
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

def actualSYBRTVTwoTermCokerComponent31 (Q : Z2.Label F) :
    (actualSYReferenceLiteralCokerFunctor31 k s a ⋙ ψ.originalHZeroEquiv31.functor).obj ⟨Q⟩ ≅
      (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) :=
  ψ.originalHZeroEquiv31.functor.mapIso (literalKSecondActualSYAugIso31 k s hFirst Q a).symm
    ≪≫ witness.iso Q

theorem actualSYBRTVTwoTermCokerClosedSquare31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31
      ((actualSYReferenceLiteralCokerFunctor31 k s a ⋙ ψ.originalHZeroEquiv31.functor).map
        (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x))
      (actualSYBRTVTwoTermCokerComponent31 k s a hFirst ψ witness Q).hom
      (actualSYBRTVTwoTermCokerComponent31 k s a hFirst ψ witness T).hom
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) := by
  let H := ψ.originalHZeroEquiv31.functor
  let q := literalKSecondActualSYAugIso31 k s hFirst Q a
  let t := literalKSecondActualSYAugIso31 k s hFirst T a
  have h := literalKSecondActualSYAug_naturality31 k s hFirst a x
  have rev := actualArrowSquare_reverseIsos31 q t h
  exact actualArrowSquare_join31 (actualArrowSquare_mapFunctor31 H rev) (witness.read x)

def actualSYBRTVInverseCokerLawFromTwoTermRead31 :
    actualSYBRTVInverseCokerLaw31 k s a ψ := by
  refine NatIso.ofComponents (fun Q => actualSYBRTVTwoTermCokerComponent31 k s a hFirst ψ witness Q.val) ?_
  rintro ⟨Q⟩ ⟨T⟩ f
  obtain ⟨x,rfl⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective f
  exact actualSYBRTVTwoTermCokerClosedSquare31 k s a hFirst ψ witness x

#print axioms ActualSYBRTVTwoTermFoldRead31
#print axioms actualSYBRTVTwoTermCokerComponent31
#print axioms actualSYBRTVTwoTermCokerClosedSquare31
#print axioms actualSYBRTVInverseCokerLawFromTwoTermRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
