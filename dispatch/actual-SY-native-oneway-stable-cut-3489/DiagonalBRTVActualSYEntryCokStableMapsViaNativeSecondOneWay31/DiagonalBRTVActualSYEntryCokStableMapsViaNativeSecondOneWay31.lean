import HigherReconstruction.DiagonalBRTVActualSYEntryCokStableMapsViaNativeSecond31
import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31

/-! Minimal ordinary Buchweitz map-side input: lift ordinary morphisms
and detect a difference factoring through finite projectives when the
ordinary quotient identifies maps. The converse is proved internally by
the actual SY projective stalk contraction (not another named input). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh BoundedQuotient
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
local notation "Qₙ" => (nativeSecondCoherentProjection31 R)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

structure SecondDerivedEntryCokStableMapsOneWay31 : Prop where
  onto (Q T : Z2.Label F) :
    Function.Surjective ((Qₙ).map
      (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩))
  kernel (Q T : Z2.Label F)
      (f g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    (Qₙ).map (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩) f =
      (Qₙ).map (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩) g →
      ∃ P : Coh R, Module.Projective R P.M ∧
        ∃ (α : (s.entryCok Q.down).M →ₗ[R] P.M) (β : P.M →ₗ[R] (s.entryCok T.down).M),
          f - g = β.comp α

theorem actualSYEntryCokStableMaps_of_sameNativeSecondOneWay31 [IsLocalRing R]
    (hCW : CW93PublishedFiniteStatement31 k R) (h : SecondDerivedEntryCokStableMapsOneWay31 k s) :
    ActualSYEntryCokStableMaps31 k s := by
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let H := actualSYCoherentProjectionFunctor31 k (R:=R)
  let N := nativeSecondCoherentProjection31 R
  let η : N ⋙ E.functor ≅ H := actualSYReferenceSecondFunctor_coherentIso31 k
  refine ⟨?_,?_⟩
  · intro Q T
    exact canonicalSigmaStableMapSurjAcrossIso31 N E H η (h.onto Q T)
  · intro Q T f g
    constructor
    · intro hp
      let X : OriginalCohCat31 R := ⟨s.entryCok Q.down⟩
      let Y : OriginalCohCat31 R := ⟨s.entryCok T.down⟩
      let f' : X ⟶ Y := f
      let g' : X ⟶ Y := g
      exact h.kernel Q T f g ((canonicalSigmaStableMapEqAcrossIso31 N E H η f' g').mp hp)
    · rintro ⟨P,hP,u,v,hfg⟩
      letI : Module.Projective R P.M := hP
      apply sub_eq_zero.mp
      rw [← map_sub, hfg]
      exact actualSYReference_factorProjective_zero31 k u v

#print axioms SecondDerivedEntryCokStableMapsOneWay31
#print axioms actualSYEntryCokStableMaps_of_sameNativeSecondOneWay31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
