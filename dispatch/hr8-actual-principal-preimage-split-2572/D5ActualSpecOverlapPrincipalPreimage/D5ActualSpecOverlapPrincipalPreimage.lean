import HROriginalKMRelativeOpenCoverRanges

/-! The actual open-locus pullback, separately from the ring chart
elaboration. The first arrow is the genuine pullback projection;
its explicitly known range identifies the preimage open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges
universe u
variable {X Q Z : Scheme.{u}} {R : CommRingCat.{u}}

set_option maxHeartbeats 250000 in
theorem nativeActualSpecOverlap_preimage_eq_principal
    (j : Spec R ⟶ X) (k : Q ⟶ X) [IsOpenImmersion k]
    (f : Z ⟶ Spec R) (l : Z ⟶ Q)
    (P : IsPullback f l j k)
    (d : R) (range : Set.range f.base = (PrimeSpectrum.basicOpen d).carrier) :
    j ⁻¹ᵁ k.opensRange = PrimeSpectrum.basicOpen d := by
  apply SetLike.coe_injective
  change j.base ⁻¹' Set.range k.base = (PrimeSpectrum.basicOpen d).carrier
  exact (range_real_left_pullback P).symm.trans range

#print axioms nativeActualSpecOverlap_preimage_eq_principal
end HigherReconstruction.D5ActualAffine
end
