import D5ActualNativeSixEndPushFromTwoPrincipalWitnesses
import D5ActualAtlasFiniteAffineIntersections

/-! A true cartesian square over the literal standard principal
immersion supplies the exact End witness, including range and scalar. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

def NativeActualContractionPrincipalWitness.from_fullPullback
    (π : X ⟶ Spec R) (e : R)
    (k : Spec (CommRingCat.of (Localization.Away e)) ⟶ X)
    (h : IsPullback k (𝟙 _) π (nativeSpecPrincipalImmersion R e)) :
    NativeActualContractionPrincipalWitness π e := by
  let q := nativeSpecPrincipalImmersion R e
  letI : IsOpenImmersion q := inferInstance
  letI : IsOpenImmersion k := by
    rw [← h.isoPullback_hom_fst]
    infer_instance
  have hr : k.opensRange = π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) := by
    rw [← h.isoPullback_hom_fst, Scheme.Hom.opensRange_comp_of_isIso,
      IsOpenImmersion.opensRange_pullback_fst_of_right, nativeSpecPrincipalImmersion_range]
  exact ⟨k, inferInstance, hr.symm, h.w.trans (Category.id_comp q)⟩

#print axioms NativeActualContractionPrincipalWitness.from_fullPullback
end HigherReconstruction.D5ActualAffine
end
