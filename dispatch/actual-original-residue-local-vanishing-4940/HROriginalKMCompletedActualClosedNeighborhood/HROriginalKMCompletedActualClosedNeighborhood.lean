import HROriginalKMPublishedCompletedClosedResidueScalar

/-! In the same completed target, any open containing the actual
closed-prime residue point is the whole affine target. This
supplies the open-neighborhood condition of Stacks 0E7D(2). -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
universe u

private theorem localSpectrum_neighborhood_eq_top {R : Type u} [CommRing R] [IsLocalRing R]
    (m : PrimeSpectrum R) (hm : m.asIdeal = IsLocalRing.maximalIdeal R)
    (U : TopologicalSpace.Opens (PrimeSpectrum R)) (h : m ∈ U) : U = ⊤ := by
  obtain ⟨W,⟨f,rfl⟩,hf,hWU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).isOpen_iff.mp U.isOpen m h
  have hfm : f ∉ IsLocalRing.maximalIdeal R := by
    rw [← hm]
    exact (PrimeSpectrum.mem_basicOpen f m).mp hf
  apply top_unique
  intro p _
  apply hWU
  exact (PrimeSpectrum.mem_basicOpen f p).mpr
    (fun hp => hfm ((IsLocalRing.le_maximalIdeal p.isPrime.ne_top) hp))

variable {K : Type u} [Field K] [CharZero K] (c : K)
attribute [local instance] originalCompletedResidueTarget_local

theorem originalCompletedClosedResidue_comap_bot :
    PrimeSpectrum.comap (residue c) (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) =
      originalCompletedClosedResiduePoint c := by
  apply PrimeSpectrum.ext
  change RingHom.ker (residue c) = (originalCompletedClosedResiduePoint c).asIdeal
  exact (originalCompletedClosedGroundRead_kernel c).trans (originalCompletedClosedResiduePoint_actualMax c).symm

theorem originalCompletedClosedResidue_neighborhood_eq_top
    (U : (Spec (CommRingCat.of (Local.BaseRing c))).Opens)
    (h : originalCompletedClosedResiduePoint c ∈ U) : U = ⊤ :=
  localSpectrum_neighborhood_eq_top (originalCompletedClosedResiduePoint c)
    (originalCompletedClosedResiduePoint_actualMax c) U h

theorem originalCompletedActualResidue_neighborhood_eq_top
    (U : (Spec (CommRingCat.of (Local.BaseRing c))).Opens)
    (h : (Spec.map (CommRingCat.ofHom (residue c))).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ∈ U) :
    U = ⊤ := by
  apply originalCompletedClosedResidue_neighborhood_eq_top c U
  change PrimeSpectrum.comap (residue c) (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ∈ U at h
  rwa [originalCompletedClosedResidue_comap_bot c] at h

#print axioms originalCompletedClosedResidue_comap_bot
#print axioms originalCompletedClosedResidue_neighborhood_eq_top
#print axioms originalCompletedActualResidue_neighborhood_eq_top
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
