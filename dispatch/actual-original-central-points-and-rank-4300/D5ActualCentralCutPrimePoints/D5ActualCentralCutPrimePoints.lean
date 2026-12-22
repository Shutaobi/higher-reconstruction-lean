import D5ActualCentralCutRingPushout
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The points of the actual principal quotient are precisely the
primes containing that element. This keeps the scheme itself defined
by the entire principal ideal (not its radical). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {R : Type u} [CommRing R]

theorem actualCentralCutPrimePoints_iff (t : R) (x : PrimeSpectrum R) :
    (∃ y : PrimeSpectrum (ActualCentralCutRing t), PrimeSpectrum.comap (actualCentralCutMap t) y = x) ↔
      t ∈ x.asIdeal := by
  have h : RingHom.ker (actualCentralCutMap t) = Ideal.span ({t} : Set R) := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  change x ∈ Set.range (PrimeSpectrum.comap (actualCentralCutMap t)) ↔ _
  rw [PrimeSpectrum.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, h]
  change Ideal.span ({t} : Set R) ≤ x.asIdeal ↔ _
  exact Ideal.span_le.trans Set.singleton_subset_iff

#print axioms actualCentralCutPrimePoints_iff
end HigherReconstruction.D5ActualAffine
end
