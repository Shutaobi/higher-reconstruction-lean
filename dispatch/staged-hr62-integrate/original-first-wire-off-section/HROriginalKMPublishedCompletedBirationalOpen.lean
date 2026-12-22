import HROriginalKMPublishedCompletedDyDensity
import HROriginalKMPublishedIndependentOffIso

/-! The original completed contraction is an isomorphism between
actual dense opens on both sides. The target open is the specified
literal complement of the marked section, and its source is the
inverse image, not a different dense subset. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentOffIso HROriginalCompletedOffSectionIso
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem originalCompletedTarget_Dy_le_offSection :
    (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c))) ⊆
      (originalCompletedOffSectionOpen c : Set (PrimeSpectrum (Local.BaseRing c))) := by
  intro x hx
  exact Or.inl hx

theorem originalPublishedCompleted_offSection_dense_iso :
    Dense (originalCompletedOffSectionOpen c : Set (PrimeSpectrum (Local.BaseRing c))) ∧
      Dense ((publishedIndependentCompletedContraction K c i hi).base ⁻¹'
        (originalCompletedOffSectionOpen c : Set (PrimeSpectrum (Local.BaseRing c)))) ∧
      IsIso ((publishedIndependentCompletedContraction K c i hi) ∣_ originalCompletedOffSectionOpen c) :=
  ⟨(originalCompletedTarget_Dy_dense K c).mono (originalCompletedTarget_Dy_le_offSection K c),
    (originalPublishedCompleted_Dy_dense K c i hi).mono
      (Set.preimage_mono (originalCompletedTarget_Dy_le_offSection K c)),
    publishedIndependentCompleted_offSection_isIso c i hi⟩

#print axioms originalPublishedCompleted_offSection_dense_iso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
