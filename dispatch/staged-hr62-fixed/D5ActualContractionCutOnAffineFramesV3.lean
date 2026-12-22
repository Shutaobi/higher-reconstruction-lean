import D5ActualChartRingIsoSameScalar
import D5ActualPrincipalCoverSectionLocalization
import D5ActualPrincipalTrivializingRefinement
import D5ActualAtlasFiniteIntersectionTFiniteProjective

/-! On any actual affine open of the given contraction, cutting
by the inverse of a principal target open localizes the same
section module at the literal image of the target denominator.
The given pointwise local frames need not be one global frame. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A R : CommRingCat.{u}}

theorem nativeActualContractionSections_localized_on_affine_cut
    (j : Spec A ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec R)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (a : R)
    (T : X.Modules) (frames : NativeActualTPointwiseSplit T j.opensRange) :
    NativeActualSectionFaceLocalizesAtOriginal
      (⊤ : X.Opens) j.opensRange (π ⁻¹ᵁ (PrimeSpectrum.basicOpen a) ⊓ j.opensRange)
      le_top inf_le_right T (Submonoid.powers (nativeActualContractionGammaHom π a)) := by
  classical
  let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen a) ⊓ j.opensRange
  let F := (nativeOriginalChart_exists_finitePrincipalFrames j T frames).some
  let I := {x : PrimeSpectrum A // x ∈ F.chosen}
  letI : Fintype I := inferInstance
  letI : DecidableEq I := Classical.decEq I
  have pre : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen (b.hom a) := by
    change (j ≫ π) ⁻¹ᵁ (PrimeSpectrum.basicOpen a) ⊓ j ⁻¹ᵁ j.opensRange = _
    rw [read, j.preimage_opensRange, inf_top_eq]
    exact nativeSpecBasePrincipal_preimage b a
  have loc := nativeActualPrincipalSectionLocalization_of_trivializingCover j T
    (fun l : I => nativeActualChartBasicOpen j (F.coeff l)) F.coeff
    (fun l => nativeActualChartBasicOpen_le j (F.coeff l))
    (fun l => nativeActualChartBasicOpen_preimage j (F.coeff l)) F.cover
    (fun l => Fin (F.rank l)) F.frame W (b.hom a) inf_le_right pre
  let B : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let D : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  letI : Algebra B D := (nativeActualOpenRingRestriction ⊤ j.opensRange le_top).toAlgebra
  letI : Module D (chartSections W T) := nativeActualSectionModule j.opensRange W inf_le_right T
  let f : chartSections j.opensRange T →ₗ[D] chartSections W T :=
    nativeActualSectionsRestriction j.opensRange W inf_le_right T
  change IsLocalizedModule ((Submonoid.powers (nativeActualContractionGammaHom π a)).map
    (algebraMap B D).toMonoidHom) f
  rw [Submonoid.map_powers]
  have denominator : (nativeActualChartRingIso j).inv (b.hom a) =
      algebraMap B D (nativeActualContractionGammaHom π a) :=
    nativeActualContractionChart_inverse_reads_scalar j π b read a
  exact (congrArg (fun r : D => IsLocalizedModule (Submonoid.powers r) f) denominator).mp loc

#print axioms nativeActualContractionSections_localized_on_affine_cut
end HigherReconstruction.D5ActualAffine
end
