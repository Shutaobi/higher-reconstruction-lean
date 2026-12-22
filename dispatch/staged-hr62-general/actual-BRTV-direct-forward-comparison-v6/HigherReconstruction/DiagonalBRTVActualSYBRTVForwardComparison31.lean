import HigherReconstruction.DiagonalBRTVActualBRTVForwardFoldRead31
import HigherReconstruction.DiagonalBRTVActualPresentedInverseData31
import HigherReconstruction.DiagonalBRTVActualSYBRTVInverseCokerLaw31

/-! The actual BRTV inverse law on literal cokernels can be checked
using the published forward-fold comparison. Here the comparison
is Θ ⋙ H⁰ψ ≅ Res₂ ⋙ Fold on the same native singular quotient, not
the desired Σ ⋙ H⁰ψ ≅ id. Both the genuine Fold and this comparison
remain explicit named inputs; no total K/R equivalence is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
open DiagonalClasses (exacts)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

variable (ψ : actualSYBRTVInverseDGRoute31 k F R)
variable {H : ActualBRTVForwardFoldFunctor31 k s}
variable (w : ActualBRTVForwardFoldRead31 k s H)
variable (j : (actualSYReferenceSecondFunctor31 k (R:=R)) ⋙ ψ.originalHZeroEquiv31.functor ≅ s.nativeKoszulAfterPerf31 ⋙ H)

omit [Fintype I] in
private theorem actualBRTVForwardTypedArrow31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    typedLiteralNativeCokerMap31 k s x = actualBRTVForwardNativeCokerArrow31 k s x := rfl

private def actualSYBRTVForwardFoldIsoTyped31 (Q : Z2.Label F) :
    ψ.originalHZeroEquiv31.functor.obj
      ((typedCoherentSecond31 R ⋙ actualSYReferenceSecondFunctor31 k (R:=R)).obj
        (typedLiteralCokerCoherent31 k s Q)) ≅
      (⟨Q⟩ : Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)) :=
  j.app (s.literalCokerSecondR31 Q) ≪≫ actualBRTVForwardFoldAtCoker31 k s w a Q

set_option maxHeartbeats 420000 in
omit [Fintype I] in
private theorem actualSYBRTVForwardJMap_read31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    actualArrowSquare31
      (ψ.originalHZeroEquiv31.functor.map (typedLiteralSYBeforeCokerMap31 k s x))
      (j.hom.app (s.literalCokerSecondR31 Q)) (j.hom.app (s.literalCokerSecondR31 T))
      ((s.nativeKoszulAfterPerf31 ⋙ H).map (typedLiteralNativeCokerMap31 k s x)) := by
  let Q₀ : SecondDerived31 R := s.literalCokerSecondR31 Q
  let T₀ : SecondDerived31 R := s.literalCokerSecondR31 T
  let f : Q₀ ⟶ T₀ := typedLiteralNativeCokerMap31 k s x
  let U := actualSYReferenceSecondFunctor31 k (R:=R) ⋙ ψ.originalHZeroEquiv31.functor
  let V := s.nativeKoszulAfterPerf31 ⋙ H
  let j' : U ≅ V := j
  have hraw : actualArrowSquare31 (U.map f) (j'.hom.app Q₀) (j'.hom.app T₀) (V.map f) :=
    j'.hom.naturality (X:=Q₀) (Y:=T₀) f
  have he : U.map f = ψ.originalHZeroEquiv31.functor.map (typedLiteralSYBeforeCokerMap31 k s x) := rfl
  exact he ▸ hraw

private theorem actualSYBRTVForwardFoldNaturality31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    actualArrowSquare31
      (ψ.originalHZeroEquiv31.functor.map (typedLiteralSYBeforeCokerMap31 k s x))
      (actualSYBRTVForwardFoldIsoTyped31 k s a ψ w j Q).hom
      (actualSYBRTVForwardFoldIsoTyped31 k s a ψ w j T).hom
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)) ⟶ ⟨T⟩
        from Table.degreeZero x) := by
  have h₀ := actualSYBRTVForwardJMap_read31 k s ψ j x
  have h₁ : actualArrowSquare31
      ((s.nativeKoszulAfterPerf31 ⋙ H).map (typedLiteralNativeCokerMap31 k s x))
      (actualBRTVForwardFoldAtCoker31 k s w a Q).hom
      (actualBRTVForwardFoldAtCoker31 k s w a T).hom
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)) ⟶ ⟨T⟩
        from Table.degreeZero x) := by
    rw [actualBRTVForwardTypedArrow31 k s x]
    exact actualBRTVForwardFoldAtCoker_read31 k s w a x
  exact actualArrowSquare_join31 h₀ h₁

def actualSYBRTVForwardPresentedInverse31 :
    ActualPresentedInverseData31 (actualSYReferenceLiteralCokerFunctor31 k s a)
      ψ.originalHZeroEquiv31.functor where
  Rep Q T := (actualBRTVForwardLiteralTable31 k F).ZMap Q.val T.val 0
  cls x := Table.degreeZero x
  surj Q T := (exacts ((actualBRTVForwardLiteralTable31 k F).hom Q.val T.val) 0).mkQ_surjective
  mid Q := (typedCoherentSecond31 R ⋙ actualSYReferenceSecondFunctor31 k (R:=R)).obj
    (typedLiteralCokerCoherent31 k s Q.val)
  step x := typedLiteralSYBeforeCokerMap31 k s x
  aug Q := (actualSYReferenceSecondFunctor_coherentIso31 k).app (typedLiteralCokerCoherent31 k s Q.val)
  fold Q := actualSYBRTVForwardFoldIsoTyped31 k s a ψ w j Q.val
  augSq x := typedLiteralSYCoker_naturality31 k s a x
  foldSq x := actualSYBRTVForwardFoldNaturality31 k s a ψ w j x

def actualSYBRTVInverseCokerLawFromForward31 :
    actualSYBRTVInverseCokerLaw31 k s a ψ :=
  (actualSYBRTVForwardPresentedInverse31 k s a ψ w j).inverseLaw

#print axioms actualBRTVForwardTypedArrow31
#print axioms actualSYBRTVForwardJMap_read31
#print axioms actualSYBRTVForwardFoldNaturality31
#print axioms actualSYBRTVForwardPresentedInverse31
#print axioms actualSYBRTVInverseCokerLawFromForward31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
