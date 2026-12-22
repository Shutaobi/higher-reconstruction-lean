import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Ideal.Maps

/-! Set-theoretic support of an actual affine fiber over a specified
maximal point. This is the extension of that exact ideal, not a
claim identifying Laurent charts, closed subschemes, or scheme fibers. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {R A : Type u} [CommRing R] [CommRing A]

theorem nativeActualSpec_comap_eq_maximal_iff
    (q : R →+* A) (x : PrimeSpectrum A) {m : Ideal R} (hm : m.IsMaximal) :
    PrimeSpectrum.comap q x = (⟨m, hm.isPrime⟩ : PrimeSpectrum R) ↔ Ideal.map q m ≤ x.asIdeal := by
  constructor
  · intro h
    have e : x.asIdeal.comap q = m := congrArg PrimeSpectrum.asIdeal h
    exact Ideal.map_le_iff_le_comap.mpr (le_of_eq e.symm)
  · intro h
    apply PrimeSpectrum.ext
    exact (hm.eq_of_le (PrimeSpectrum.comap q x).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp h)).symm

#print axioms nativeActualSpec_comap_eq_maximal_iff
end HigherReconstruction.D5ActualAffine
end
