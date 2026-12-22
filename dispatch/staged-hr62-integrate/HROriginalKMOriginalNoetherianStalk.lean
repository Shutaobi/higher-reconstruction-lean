import HROriginalKMOriginalDiskNoetherian
import HigherReconstruction.D5GeoStalk
import Mathlib.RingTheory.Polynomial.Basic

/-! The Noetherian ring at the *actual* closed point of the
original affine target, with the original quotient and the
published localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalNoetherianStalk

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalDiskNoetherian
universe u
variable {K : Type u} [Field K]

theorem actualD5AffineSurface_noetherian (c : K) : IsNoetherianRing (Surface c) := by
  letI : IsNoetherianRing (Base K) := actualD5OriginalDisk_noetherian K
  letI : IsNoetherianRing (Poly K) := inferInstanceAs (IsNoetherianRing (MvPolynomial Coord (Base K)))
  exact isNoetherianRing_of_surjective (Poly K) (Surface c) (Ideal.Quotient.mk (equation c))
    Ideal.Quotient.mk_surjective

private theorem localization_keeps_ideal_extension {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (P : Submonoid R) [IsLocalization P S] (J : Ideal S) :
    (J.comap (algebraMap R S)).map (algebraMap R S) = J := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
  intro x hx
  obtain ⟨r, p, hrp⟩ := IsLocalization.mk'_surjective P x
  have hr : algebraMap R S r ∈ J := by
    have hmul : IsLocalization.mk' S r p * algebraMap R S (p : R) ∈ J := by
      rw [hrp]
      exact J.mul_mem_right _ hx
    simpa only [IsLocalization.mk'_spec] using hmul
  have hr' : algebraMap R S r ∈ (J.comap (algebraMap R S)).map (algebraMap R S) :=
    Ideal.mem_map_of_mem _ hr
  obtain ⟨v, hv⟩ := IsUnit.exists_left_inv (IsLocalization.map_units S p)
  have hx' : v * algebraMap R S r = x := by
    rw [← IsLocalization.mk'_spec S r p, mul_comm (IsLocalization.mk' S r p), ← mul_assoc, hv, one_mul, hrp]
  rw [← hx']
  exact ((J.comap (algebraMap R S)).map (algebraMap R S)).mul_mem_left v hr'

private theorem originalLocalization_noetherian {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (P : Submonoid R) [IsLocalization P S] (h : IsNoetherianRing R) : IsNoetherianRing S := by
  let e : Ideal S ↪o Ideal R :=
    { toFun := Ideal.comap (algebraMap R S)
      inj' := Function.LeftInverse.injective (localization_keeps_ideal_extension P)
      map_rel_iff' := by
        intro J₁ J₂
        constructor
        · intro hj
          have hh : (J₁.comap (algebraMap R S)).map (algebraMap R S) ≤
              (J₂.comap (algebraMap R S)).map (algebraMap R S) := Ideal.map_mono hj
          rw [localization_keeps_ideal_extension P J₁, localization_keeps_ideal_extension P J₂] at hh
          exact hh
        · exact Ideal.comap_mono }
  rw [isNoetherianRing_iff, isNoetherian_iff] at h ⊢
  exact e.dual.wellFounded h

theorem actualD5ClosedStalk_noetherian [CharZero K] (c : K) : IsNoetherianRing (Stalk c) :=
  originalLocalization_noetherian (denominators c) (actualD5AffineSurface_noetherian c)

#print axioms actualD5AffineSurface_noetherian
#print axioms actualD5ClosedStalk_noetherian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalNoetherianStalk
