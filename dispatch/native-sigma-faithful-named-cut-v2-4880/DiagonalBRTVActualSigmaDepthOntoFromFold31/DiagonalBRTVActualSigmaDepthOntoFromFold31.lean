import HigherReconstruction.DiagonalBRTVOriginalFunctorFaithfulOfLeftInverse31
import HigherReconstruction.DiagonalBRTVActualNativeFoldInverseSigma31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVSecondDerivedMCMStalkCoverInternalAB31

/-! Once the same Fold supplies a whole left inverse to the original
Sigma, Buchweitz is used only for morphism surjectivity and density.
The ordinary kernel-to-projective-factor direction is now internal,
as is producing the finite ambient presentation of the MCM stalk. -/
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

theorem actualSYReferenceSigmaFaithful_of_nativeFold31 (hCW : CW93PublishedFiniteStatement31 k R)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).Faithful :=
  originalFunctorFaithfulOfLeftInverse31 (actualSYReferenceLiteralCokerFunctor31 k s a)
    (actualNativeFoldFromSY31 k s a hCW) (actualNativeFoldFromSY_inverseLaw31 k s a hCW w)

theorem actualSecondDerivedEntryCokStableMaps_of_onto_and_fold31
    (hCW : CW93PublishedFiniteStatement31 k R) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    SecondDerivedEntryCokStableMapsOneWay31 k s := by
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let H := actualSYCoherentProjectionFunctor31 k (R:=R)
  let N := nativeSecondCoherentProjection31 R
  let eta : N ⋙ E.functor ≅ H := actualSYReferenceSecondFunctor_coherentIso31 k
  let S := actualSYReferenceLiteralCokerFunctor31 k s a
  letI : S.Faithful := actualSYReferenceSigmaFaithful_of_nativeFold31 k s a hCW w
  refine ⟨hOn,?_⟩
  intro Q T f g hfg
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=T) a.nonzerodivisor f
  obtain ⟨y,hy⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=T) a.nonzerodivisor g
  let A : OriginalCohCat31 R := ⟨s.entryCok Q.down⟩
  let B : OriginalCohCat31 R := ⟨s.entryCok T.down⟩
  let f' : A ⟶ B := f
  let g' : A ⟶ B := g
  have hs := (canonicalSigmaStableMapEqAcrossIso31 N E H eta f' g').mpr hfg
  let Cok := (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap
    (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
  have he := (actualSYReferenceLiteralCokerFunctor_read31 k s a x).trans
    ((congrArg Cok hx).trans (hs.trans
      ((congrArg Cok hy).symm.trans (actualSYReferenceLiteralCokerFunctor_read31 k s a y).symm)))
  have hxy : Table.degreeZero x = Table.degreeZero y := S.map_injective he
  obtain ⟨P,hP,u,v,huv⟩ := (s.originalLiteralStableCoker_class_iff31 x y a.nonzerodivisor).mp hxy
  exact ⟨P,hP,u,v,by simpa only [hx,hy] using huv⟩

theorem actualSYReferenceSigmaIsEquivalence_of_depth_onto_fold31
    (hCW : CW93PublishedFiniteStatement31 k R) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualSYReferenceSigmaIsEquivalence_of_sameNativeClassicalOneWay31 k s a hCW
    (secondDerivedPresentedStalkCover_of_mcmDepth31 k s a d hcard hObj)
    (actualSecondDerivedEntryCokStableMaps_of_onto_and_fold31 k s a hCW hOn w)

#print axioms actualSYReferenceSigmaFaithful_of_nativeFold31
#print axioms actualSecondDerivedEntryCokStableMaps_of_onto_and_fold31
#print axioms actualSYReferenceSigmaIsEquivalence_of_depth_onto_fold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
