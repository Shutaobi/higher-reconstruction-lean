import HigherReconstruction.D5GeoAdicCriteria
import HigherReconstruction.D5GeoDiskFinite
import HigherReconstruction.D5GeoAxis

/-! The exact original coefficient ring of the first arc really is
complete at its parameter ideal.  Precompleteness descends from the
already verified ordinary complete four-variable ring along the
actual section. Hausdorffness is the one-variable coefficient check. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

omit [CharZero K] in
theorem actualArcDisk_map_ordinary :
    Ideal.map (singSection c).toRingHom (ordinary K) = tIdeal K := by
  apply le_antisymm (section_map_ordinary c)
  rw [tIdeal]
  apply ((Ideal.map (singSection c).toRingHom (ordinary K)).span_singleton_le_iff_mem).mpr
  have hX : (MvPowerSeries.X V.t : S K) ∈ ordinary K :=
    Ideal.subset_span ⟨V.t, rfl⟩
  have hx := Ideal.mem_map_of_mem (singSection c).toRingHom hX
  change singSection c (MvPowerSeries.X V.t) ∈
    Ideal.map (singSection c).toRingHom (ordinary K) at hx
  rw [singSection_X] at hx
  exact hx

private theorem precomplete_of_mapped_ordinary {A B : Type u} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (σ : A →+* B) (hs : Function.Surjective σ)
    (he : I.map σ = J) [IsPrecomplete I A] : IsPrecomplete J B :=
  he ▸ Jets.precomplete_quotient (I := I) σ hs

omit [CharZero K] in
theorem actualArcDisk_precomplete : IsPrecomplete (tIdeal K) (Base K) := by
  let σ : S K →+* Base K := (singSection (0 : K)).toRingHom
  letI : IsPrecomplete (ordinary K) (S K) := (complete (K := K)).toIsPrecomplete
  have hs : Function.Surjective σ := fun a => ⟨Section.axis a, Section.on_axis (0 : K) a⟩
  have he : Ideal.map σ (ordinary K) = tIdeal K := actualArcDisk_map_ordinary (0 : K)
  exact precomplete_of_mapped_ordinary (ordinary K) (tIdeal K) σ hs he

private theorem hausdorff_of_injective_power_map {A B : Type u} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (φ : A →+* B)
    (hi : Function.Injective φ) (hm : Ideal.map φ I ≤ J)
    (hJ : ∀ y : B, (∀ n : ℕ, y ∈ J ^ n) → y = 0) : IsHausdorff I A := by
  constructor
  intro x hx
  apply hi
  rw [map_zero]
  apply hJ
  intro n
  have hx' : x ∈ I ^ n := by simpa only [sub_zero] using (Jets.smod.mp (hx n))
  have h : φ x ∈ Ideal.map φ (I ^ n) := Ideal.mem_map_of_mem φ hx'
  rw [Ideal.map_pow] at h
  exact pow_le_pow_left' hm n h

private def actualArcDiskAxis : PowerSeries K →+* S K := Section.axis.toRingHom

omit [CharZero K] in
private theorem actualArcDiskAxis_injective : Function.Injective (actualArcDiskAxis (K := K)) :=
  (show Function.LeftInverse (singSection (0 : K)).toRingHom (actualArcDiskAxis (K := K)) from
    Section.on_axis (0 : K)).injective

omit [CharZero K] in
private theorem actualArcDiskAxis_map_le :
    Ideal.map (actualArcDiskAxis (K := K)) (tIdeal K) ≤ ordinary K := by
  rw [tIdeal, Ideal.map_span, Set.image_singleton]
  apply ((ordinary K).span_singleton_le_iff_mem).mpr
  change Section.axis (PowerSeries.X : Base K) ∈ ordinary K
  rw [Section.axis_X]
  exact Ideal.subset_span ⟨V.t, rfl⟩

omit [CharZero K] in
theorem actualArcDisk_hausdorff : IsHausdorff (tIdeal K) (Base K) :=
  hausdorff_of_injective_power_map (tIdeal K) (ordinary K) (actualArcDiskAxis (K := K))
    actualArcDiskAxis_injective actualArcDiskAxis_map_le (fun _ hy => separated hy)

omit [CharZero K] in
theorem actualArcDisk_isAdicComplete : IsAdicComplete (tIdeal K) (Base K) :=
  { toIsHausdorff := actualArcDisk_hausdorff
    toIsPrecomplete := actualArcDisk_precomplete }

#print axioms actualArcDisk_map_ordinary
#print axioms actualArcDisk_precomplete
#print axioms actualArcDisk_hausdorff
#print axioms actualArcDisk_isAdicComplete
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
