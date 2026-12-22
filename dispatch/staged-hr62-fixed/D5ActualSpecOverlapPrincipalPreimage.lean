import HROriginalKMPrincipalRingScheme
import HROriginalKMRelativeOpenCoverRanges

/-! If the actual intersection of two charts is `Spec S`, and its
given arrow into the anchor chart is a literal one-element
localization, then the inverse image of the other actual open is
that principal open in the actual anchor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges
universe u
variable {X : Scheme.{u}} {R Q S : CommRingCat.{u}}

theorem nativeActualSpecOverlap_preimage_eq_principal
    (j : Spec R ⟶ X) (k : Spec Q ⟶ X) [IsOpenImmersion k]
    (f : R →+* S) (l : Spec S ⟶ Spec Q)
    (P : IsPullback (exactSpecMap f) l j k)
    (d : R) (e : Localization.Away d ≃+* S)
    (read : e.toRingHom.comp (algebraMap R (Localization.Away d)) = f) :
    j ⁻¹ᵁ k.opensRange = PrimeSpectrum.basicOpen d := by
  apply SetLike.coe_injective
  change j.base ⁻¹' Set.range k.base = (PrimeSpectrum.basicOpen d).carrier
  exact (range_real_left_pullback P).symm.trans (exactSpec_principalRange f d e read)

#print axioms nativeActualSpecOverlap_preimage_eq_principal
end HigherReconstruction.D5ActualAffine
end
