import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaEquivViaSameNativeClassicalOneWay31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31

/-! For the same Σ, prove fullness from the precise ordinary
surjectivity on its actual native cokernels. No kernel condition
or assumed Σ fullness is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

def SecondDerivedEntryCokMapsOnto31 : Prop :=
  ∀ Q T : Z2.Label F, Function.Surjective ((nativeSecondCoherentProjection31 R).map
    (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩))

theorem actualSYReferenceSigmaFull_of_nativeOnto31 (hCW : CW93PublishedFiniteStatement31 k R)
    (hOn : SecondDerivedEntryCokMapsOnto31 k s) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).Full := by
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let H := actualSYCoherentProjectionFunctor31 k (R:=R)
  let N := nativeSecondCoherentProjection31 R
  let eta : N ⋙ E.functor ≅ H := actualSYReferenceSecondFunctor_coherentIso31 k
  refine ⟨?_⟩
  intro Q T u
  have hOnSY := canonicalSigmaStableMapSurjAcrossIso31 N E H eta (hOn Q.val T.val)
  obtain ⟨f,hf⟩ := hOnSY u
  obtain ⟨y,hy⟩ := s.originalLiteralCoker_lift31 (Q:=Q.val) (T:=T.val) a.nonzerodivisor f
  refine ⟨Table.degreeZero y,?_⟩
  exact (actualSYReferenceLiteralCokerFunctor_read31 k s a y).trans
    ((congrArg ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap
      (M:=s.entryCok Q.val.down) (N:=s.entryCok T.val.down)) hy).trans hf)

#print axioms SecondDerivedEntryCokMapsOnto31
#print axioms actualSYReferenceSigmaFull_of_nativeOnto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
