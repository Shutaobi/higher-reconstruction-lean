import HigherReconstruction.DiagonalBRTVCanonicalSigmaStableMapsAcrossIso31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaFullFaithfulStableMaps31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31

/-! Transfer the precisely named Buchweitz ordinary map input from the
actual native second quotient into the same literal SY cokernel functor.
The known actual coherent Θ natural iso transports maps, not just
objects. No Σ equivalence is used to obtain the ordinary map condition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

abbrev nativeSecondCoherentProjection31 (R : Type u) [CommRing R] :=
  OriginalCohCat31.stalkFunctor31 R ⋙ (qAc R ⋙ qPerf31 R)
local notation "Qₙ" => (nativeSecondCoherentProjection31 R)

structure SecondDerivedEntryCokStableMaps31 : Prop where
  onto (Q T : Z2.Label F) :
    Function.Surjective ((Qₙ).map
      (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩))
  equal_iff (Q T : Z2.Label F)
      (f g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    (Qₙ).map (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩) f =
      (Qₙ).map (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩) g ↔
      ∃ P : Coh R, Module.Projective R P.M ∧
        ∃ (α : (s.entryCok Q.down).M →ₗ[R] P.M) (β : P.M →ₗ[R] (s.entryCok T.down).M),
          f - g = β.comp α

theorem actualSYEntryCokStableMaps_of_sameNativeSecond31 [IsLocalRing R]
    (hCW : CW93PublishedFiniteStatement31 k R) (h : SecondDerivedEntryCokStableMaps31 k s) :
    ActualSYEntryCokStableMaps31 k s := by
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let H := actualSYCoherentProjectionFunctor31 k (R:=R)
  let N := nativeSecondCoherentProjection31 R
  let η : N ⋙ E.functor ≅ H := actualSYReferenceSecondFunctor_coherentIso31 k
  refine ⟨?_,?_⟩
  · intro Q T
    exact canonicalSigmaStableMapSurjAcrossIso31 N E H η (h.onto Q T)
  · intro Q T f g
    let X : OriginalCohCat31 R := ⟨s.entryCok Q.down⟩
    let Y : OriginalCohCat31 R := ⟨s.entryCok T.down⟩
    let f' : X ⟶ Y := f
    let g' : X ⟶ Y := g
    exact (canonicalSigmaStableMapEqAcrossIso31 N E H η f' g').trans (h.equal_iff Q T f g)

#print axioms SecondDerivedEntryCokStableMaps31
#print axioms actualSYEntryCokStableMaps_of_sameNativeSecond31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
