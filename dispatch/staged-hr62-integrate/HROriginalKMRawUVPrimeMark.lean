import HROriginalKMRawUVNativeResidualMarks

/-! Same original residual principal on the two actual reciprocal
first chart readings, down to prime (rather than geometric) points. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVPrimeMark

open HROriginalKMPrincipalRingScheme HROriginalKMRawUCoverNativeOpens HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualRawUVToV_reads (f : Fin 4 → Bool) :
    actualRawUVToV K f =
      exactSpecMap ((originalRawWholeFirstRatioTransition K f).symm.toRingHom.comp (actualRawVFirstOpenRead K f)) := by
  change exactSpecMap (originalRawWholeFirstRatioTransition K f).symm.toRingHom ≫
    exactSpecMap (actualRawVFirstOpenRead K f) = _
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem rawUV_prime_residualMark (f : Fin 4 → Bool) (J : Finset (Fin 4)) (x : actualRawUVChart K f) :
    (actualRawUVIncl K f).base x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K false f J) ↔
      (actualRawUVToV K f).base x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K true f J) := by
  rw [actualRawUVToV_reads]
  change PrimeSpectrum.comap (actualRawUVRingRead K f) x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K false f J) ↔
    PrimeSpectrum.comap ((originalRawWholeFirstRatioTransition K f).symm.toRingHom.comp (actualRawVFirstOpenRead K f)) x ∈
      PrimeSpectrum.basicOpen (rawSameSideDen K true f J)
  simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.comp_apply,
    RingEquiv.coe_toRingHom, actualRawUVNativeResidualMark_reads_symm]

#print axioms actualRawUVToV_reads
#print axioms rawUV_prime_residualMark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVPrimeMark
