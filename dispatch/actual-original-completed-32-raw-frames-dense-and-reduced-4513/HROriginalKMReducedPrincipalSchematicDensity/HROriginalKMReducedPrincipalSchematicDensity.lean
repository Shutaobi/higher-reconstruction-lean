import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.Away.Basic

/-! A dense principal open of a reduced affine scheme is
schematically dense. This directly verifies the usual affine
kernel criterion, without replacing a dense set by its closure
as a reduced scheme or assuming any base-change flatness. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMReducedPrincipalClosure
universe u v
variable {R : Type u} [CommRing R] [IsReduced R] (d : R)

theorem reducedDensePrincipal_away_injective
    (hd : Dense (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R))) :
    Function.Injective (algebraMap R (Localization.Away d)) := by
  intro a b hab
  apply sub_eq_zero.mp
  let z := a - b
  have hz : algebraMap R (Localization.Away d) z = 0 := by
    change algebraMap R (Localization.Away d) (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq d
    (hz.trans (map_zero (algebraMap R (Localization.Away d))).symm)
  have hZ : (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R)) ⊆ PrimeSpectrum.zeroLocus {z} := by
    intro p hp
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change z ∈ p.asIdeal
    change d ∉ p.asIdeal at hp
    have hz' : d^n * z ∈ p.asIdeal := by
      rw [hn, mul_zero]
      exact p.asIdeal.zero_mem
    exact (p.isPrime.mem_or_mem hz').resolve_left (fun H => hp (p.isPrime.mem_of_pow_mem n H))
  have hAll := closure_minimal hZ (PrimeSpectrum.isClosed_zeroLocus {z})
  rw [hd.closure_eq] at hAll
  have hnil : Ideal.span {z} ≤ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro p ⟨_, hp⟩
    rw [Ideal.span_singleton_le_iff_mem]
    exact ((PrimeSpectrum.mem_zeroLocus ⟨p, hp⟩ {z}).mp
      (hAll (Set.mem_univ ⟨p, hp⟩))) (Set.mem_singleton _)
  exact (show IsNilpotent z from hnil (Ideal.subset_span (Set.mem_singleton _))).eq_zero

theorem reducedDensePrincipal_ker_comp_same
    {B : Type v} [CommRing B] (q : B →+* R)
    (hd : Dense (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R))) :
    RingHom.ker ((algebraMap R (Localization.Away d)).comp q) = RingHom.ker q := by
  ext x
  change algebraMap R (Localization.Away d) (q x) = 0 ↔ q x = 0
  constructor
  · intro h
    exact reducedDensePrincipal_away_injective d hd
      (h.trans (map_zero (algebraMap R (Localization.Away d))).symm)
  · intro h
    rw [h, map_zero]

#print axioms reducedDensePrincipal_away_injective
#print axioms reducedDensePrincipal_ker_comp_same
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMReducedPrincipalClosure
