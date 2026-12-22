import HigherReconstruction.DiagonalBRTVLiteralCokerProjectiveFactorOfSigmaFaithful21
import HigherReconstruction.DiagonalBRTVActualSYEntryCokStableMapsViaNativeSecond31
import HigherReconstruction.DiagonalBRTVActualSYFiniteQuartetOrlovApplication31

/-! Equality of the same two original coherent Coker maps in the
actual second Verdier quotient detects a finite-projective difference.
The coherent natural comparison transports this equality to the
canonical Sigma read; faithfulness comes from the same verified
finite quartet, not from a separately supplied stable-map kernel.
No graded triangle functor or change of quotient model is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (K : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedVerdier31 s K) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
local notation "N₀" => (nativeSecondCoherentProjection31 R)
set_option maxRecDepth 4700

include K Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn in
theorem actualNativeSecondLiteralCoker_kernel_of_sameFiniteQuartet21
    (Q T : Z2.Label F)
    (f g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (same : (N₀).map (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩) f =
      (N₀).map (X:=⟨s.entryCok Q.down⟩) (Y:=⟨s.entryCok T.down⟩) g) :
    ∃ P₀ : Coh R, Module.Projective R P₀.M ∧
      ∃ (α : (s.entryCok Q.down).M →ₗ[R] P₀.M)
        (β : P₀.M →ₗ[R] (s.entryCok T.down).M), f - g = β.comp α := by
  let Sigma := actualSYReferenceLiteralCokerFunctor31 k s a
  letI : Sigma.IsEquivalence :=
    actualSYFiniteQuartetCokerIsEquivalence31 s K Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  have hSigma : Sigma.Faithful := inferInstance
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let H := actualSYCoherentProjectionFunctor31 k (R:=R)
  let N := (N₀)
  let eta : N ⋙ E.functor ≅ H := actualSYReferenceSecondFunctor_coherentIso31 k
  let A : OriginalCohCat31 R := ⟨s.entryCok Q.down⟩
  let B : OriginalCohCat31 R := ⟨s.entryCok T.down⟩
  let f' : A ⟶ B := f
  let g' : A ⟶ B := g
  have hΘ : H.map f' = H.map g' :=
    (canonicalSigmaStableMapEqAcrossIso31 N E H eta f' g').mpr same
  exact actualSYReferenceLiteralCoker_projectiveFactor_of_faithful21 k s a hSigma Q T f g hΘ

#print axioms actualNativeSecondLiteralCoker_kernel_of_sameFiniteQuartet21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
