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

theorem actualArcDisk_isAdicComplete : IsAdicComplete (tIdeal K) (Base K) := by
  let c : K := 0
  letI : IsAdicComplete (ordinary K) (S K) := complete
  have hs : Function.Surjective (singSection c).toRingHom := fun a =>
    ⟨Section.axis a, Section.on_axis c a⟩
  have hpre := Jets.precomplete_quotient (I := ordinary K) (singSection c).toRingHom hs
  rw [actualArcDisk_map_ordinary c] at hpre
  refine { toIsHausdorff := ?_, toIsPrecomplete := hpre }
  constructor
  intro f hf
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact PowerSeries.coeff_of_lt_order ((ENat.coe_lt_coe.mpr (Nat.lt_succ_self n)).trans_le
    (order_of_tIdeal (n+1) (Jets.smod.mp (hf (n+1)))))

#print axioms actualArcDisk_map_ordinary
#print axioms actualArcDisk_isAdicComplete
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
