import D5ActualOriginalOffSectionAffineCoordinates
import HROriginalKMSixCompletedContraction

/-! The actual completed regular-pair cuts are inverse opens from
the same fixed affine target. This checks the denominator on the
given map, not a certificate that the contraction is an isomorphism
on either open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

theorem nativeActualAdic_preimage_offSectionDy :
    (Spec.map (CommRingCat.ofHom (morphism c))) ⁻¹ᵁ PrimeSpectrum.basicOpen (offSectionDy c) =
      PrimeSpectrum.basicOpen (Local.dy c) := by
  ext x
  change morphism c (offSectionDy c) ∉ x.asIdeal ↔ (Local.dy c) ∉ x.asIdeal
  rw [morphism_offSectionDy]

theorem nativeActualAdic_preimage_offSectionDz :
    (Spec.map (CommRingCat.ofHom (morphism c))) ⁻¹ᵁ PrimeSpectrum.basicOpen (offSectionDz c) =
      PrimeSpectrum.basicOpen (Local.dz c) := by
  ext x
  change morphism c (offSectionDz c) ∉ x.asIdeal ↔ (Local.dz c) ∉ x.asIdeal
  rw [morphism_offSectionDz]

#print axioms nativeActualAdic_preimage_offSectionDy
#print axioms nativeActualAdic_preimage_offSectionDz
end HigherReconstruction.D5ActualAffine
end
