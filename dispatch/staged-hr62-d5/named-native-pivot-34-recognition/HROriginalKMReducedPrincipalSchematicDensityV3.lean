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
  let f : R →+* Localization.Away d := algebraMap R (Localization.Away d)
  have hRange : DenseRange (PrimeSpectrum.comap f) := by
    change Dense (Set.range (PrimeSpectrum.comap f))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
    exact hd
  have hk := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mp hRange
  intro a b hab
  apply sub_eq_zero.mp
  have hz : a - b ∈ RingHom.ker f := RingHom.mem_ker.mpr
    ((map_sub f a b).trans (sub_eq_zero.mpr hab))
  exact (show IsNilpotent (a - b) from hk hz).eq_zero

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
