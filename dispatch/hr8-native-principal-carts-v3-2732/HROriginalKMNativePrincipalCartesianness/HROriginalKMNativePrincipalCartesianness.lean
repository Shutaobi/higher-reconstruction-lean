import HROriginalKMNativePullbackRange
import HROriginalKMPrincipalRingScheme

/-! Pulling a literal principal affine open back along a ring
reading sends its mark to its actual image. This upgrades a verified
ring comparison + the two specified localization isomorphisms to a
native Scheme pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativePrincipalCartesianness
open HROriginalKMPrincipalRingScheme
universe u
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable (d : R) (φ : R →+* A) (ρ : R →+* S) (σ : A →+* B) (ψ : S →+* B)
variable (e : Localization.Away d ≃+* S) (e' : Localization.Away (φ d) ≃+* B)
variable (hρ : ρ = e.toRingHom.comp (algebraMap R (Localization.Away d)))
variable (hσ : σ = e'.toRingHom.comp (algebraMap A (Localization.Away (φ d))))

theorem nativeSpec_principal_pair_read (h : σ.comp φ = ψ.comp ρ) :
    exactSpecMap σ ≫ exactSpecMap φ = exactSpecMap ψ ≫ exactSpecMap ρ := by
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

include hρ hσ in
theorem nativeSpec_principal_pair_pullback (h : σ.comp φ = ψ.comp ρ) :
    IsPullback (exactSpecMap σ) (exactSpecMap ψ) (exactSpecMap φ) (exactSpecMap ρ) := by
  letI := exactSpec_principalOpen ρ d e hρ.symm
  letI := exactSpec_principalOpen σ (φ d) e' hσ.symm
  refine nativePullback_from_preimage (nativeSpec_principal_pair_read φ ρ σ ψ h) ?_
  rw [exactSpec_principalRange σ (φ d) e' hσ.symm, exactSpec_principalRange ρ d e hρ.symm]
  ext x
  change x ∈ PrimeSpectrum.basicOpen (φ d) ↔ PrimeSpectrum.comap φ x ∈ PrimeSpectrum.basicOpen d
  simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]

#print axioms nativeSpec_principal_pair_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativePrincipalCartesianness
