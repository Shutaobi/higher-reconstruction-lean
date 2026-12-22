import HigherReconstruction.D5NativeKMPrincipalOpen
import D5NativeKMBasePrincipalRingFace

/-! Restrict the actual first KM graph overlap and its arrow to a fixed
principal open of the original completed base. Its image in the same
actual chart uses the product of the two actual denominators. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K]

theorem kmChartOverlap_basePrincipal_image (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    (overlapToChart c d) ''ᵁ (kmOverlapBasePrincipalOpen c d s) =
      PrimeSpectrum.basicOpen (coord d * ((chartCoeff c d) s)) := by
  rw [← kmChartOverlap_basePrincipal_preimage c d s,
    (overlapToChart c d).image_preimage_eq_opensRange_inter,
    exact_principal_range c d, PrimeSpectrum.basicOpen_mul] <;> rfl

#print axioms kmChartOverlap_basePrincipal_image

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
