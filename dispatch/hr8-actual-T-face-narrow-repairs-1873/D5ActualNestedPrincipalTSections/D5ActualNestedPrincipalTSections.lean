import D5ActualPrincipalCoverSectionLocalization
import D5ActualPrincipalTrivializingRefinement
import D5ActualAtlasFiniteIntersectionRingLocalization
import D5ActualAtlasFiniteIntersectionTFiniteProjective

/-! On the original affine chart of the original X, the actual
restriction Γ(W,T) → Γ(Z,T) is its specified localization at the
image of b in Γ(W,O_X), when W and Z are nested principal images.
Use local frames of the same T on W itself. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualNestedPrincipalOpenSections_localizes_of_pointwiseFrames
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (W Z : X.Opens) (a b : A) (hW : W ≤ j.opensRange) (hZ : Z ≤ W)
    (readW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) (readZ : j ⁻¹ᵁ Z = PrimeSpectrum.basicOpen b)
    (pointT : NativeActualTPointwiseSplit T W) :
    letI : Module (X.presheaf.obj (op W)) (chartSections Z T) :=
      nativeActualSectionModule W Z hZ T
    IsLocalizedModule (Submonoid.powers ((nativeActualPrincipalOpenRingIso j W a hW readW).inv
      (algebraMap A (Localization.Away a) b)))
      (show chartSections W T →ₗ[X.presheaf.obj (op W)] chartSections Z T from
        nativeActualSectionsRestriction W Z hZ T) := by
  classical
  let k := nativeSpecPrincipalImmersion A a ≫ j
  letI : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have same : k.opensRange = W := nativeActualPrincipalImmersion_range j W a hW readW
  have read : k ⁻¹ᵁ Z = PrimeSpectrum.basicOpen (algebraMap A (Localization.Away a) b) := by
    change nativeSpecPrincipalImmersion A a ⁻¹ᵁ (j ⁻¹ᵁ Z) = _
    rw [readZ]
    exact nativeSpecBasePrincipal_preimage
      (CommRingCat.ofHom (algebraMap A (Localization.Away a))) b
  subst W
  let F := (nativeOriginalChart_exists_finitePrincipalFrames k T pointT).some
  let I := {y : PrimeSpectrum (Localization.Away a) // y ∈ F.chosen}
  letI : Fintype I := inferInstance
  letI : DecidableEq I := Classical.decEq I
  exact nativeActualPrincipalSectionLocalization_of_trivializingCover k T
    (fun i : I => nativeActualChartBasicOpen k (F.coeff i)) F.coeff
    (fun i => nativeActualChartBasicOpen_le k (F.coeff i))
    (fun i => nativeActualChartBasicOpen_preimage k (F.coeff i))
    F.cover (fun i => Fin (F.rank i)) F.frame Z
    (algebraMap A (Localization.Away a) b) hZ read

#print axioms nativeActualNestedPrincipalOpenSections_localizes_of_pointwiseFrames
end HigherReconstruction.D5ActualAffine
end
