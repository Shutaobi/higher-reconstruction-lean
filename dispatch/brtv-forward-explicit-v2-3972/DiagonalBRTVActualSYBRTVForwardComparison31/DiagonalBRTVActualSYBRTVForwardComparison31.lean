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

def actualSYBRTVForwardPresentedInverse31 :
    ActualPresentedInverseData31 (actualSYReferenceLiteralCokerFunctor31 k s a)
      ψ.originalHZeroEquiv31.functor where
  Rep Q T := (actualBRTVForwardLiteralTable31 k F).ZMap Q.val T.val 0
  cls x := Table.degreeZero x
  surj Q T := (exacts ((actualBRTVForwardLiteralTable31 k F).hom Q.val T.val) 0).mkQ_surjective
  mid Q := (actualSYReferenceSecondFunctor31 k (R:=R)).obj (s.literalCokerSecondR31 Q.val)
  step x := (actualSYReferenceSecondFunctor31 k (R:=R)).map (actualBRTVForwardNativeCokerArrow31 k s x)
  aug Q := (actualSYReferenceSecondFunctor_coherentIso31 k).app ⟨s.entryCok Q.val.down⟩
  fold Q := j.app (s.literalCokerSecondR31 Q.val) ≪≫
    actualBRTVForwardFoldAtCoker31 k s w a Q.val
  augSq x := typedLiteralSYCoker_naturality31 k s a x
  foldSq x := by
    let f := actualBRTVForwardNativeCokerArrow31 k s x
    have h₀ := actualArrowSquare_naturality31 j f
      (g:=(s.nativeKoszulAfterPerf31 ⋙ H).map f) rfl
    exact actualArrowSquare_join31 h₀ (actualBRTVForwardFoldAtCoker_read31 k s w a x)

def actualSYBRTVInverseCokerLawFromForward31 :
    actualSYBRTVInverseCokerLaw31 k s a ψ :=
  (actualSYBRTVForwardPresentedInverse31 k s a ψ w j).inverseLaw

#print axioms actualSYBRTVForwardPresentedInverse31
#print axioms actualSYBRTVInverseCokerLawFromForward31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
