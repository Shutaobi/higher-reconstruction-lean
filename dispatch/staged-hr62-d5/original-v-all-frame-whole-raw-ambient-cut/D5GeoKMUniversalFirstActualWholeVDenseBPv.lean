import D5GeoKMUniversalFirstActualVWholeBOpen

/-! The genuine old v-side D(B P_v). The already checked old B witness
survives in D(P_v), which is an actual domain, so placing B in the
denominator is only a dense restriction. No change to the whole
first v chart or to any of its exceptional fibres is made. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance firstVBPvOldRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance firstVBPvOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance firstVBPvOldAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (firstVBPvOldModule K).toDistribMulAction

private theorem actualFirstVOldPv_ne_zero : oldVProduct K ≠ 0 := by
  intro h
  letI : Nontrivial (OldVDense K) :=
    nontrivial_of_ne (oldVOpen K (originalOldVB K)) 0 (oldVDense_actual_B_ne_zero K)
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := OldVDense K) (oldVProduct K)
  change IsUnit (oldVOpen K (oldVProduct K)) at hunit
  rw [h, map_zero] at hunit
  exact not_isUnit_zero hunit

private theorem actualFirstVOldDense_domain : IsDomain (OldVDense K) := by
  letI : IsDomain (OldVChart K) := actual_universal_oldV_domain K
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (OldVDense K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (actualFirstVOldPv_ne_zero K))

abbrev ActualFirstVOldBPv := Localization.Away (oldVOpen K (originalOldVB K))

def actualFirstVOldBPvRead : OldVDense K →+* ActualFirstVOldBPv K := algebraMap _ _

theorem actualFirstVOldBPvRead_injective : Function.Injective (actualFirstVOldBPvRead K) := by
  intro x y hxy
  letI : IsDomain (OldVDense K) := actualFirstVOldDense_domain K
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := ActualFirstVOldBPv K)
    (oldVOpen K (originalOldVB K)) hxy
  exact mul_left_cancel₀ (pow_ne_zero n (oldVDense_actual_B_ne_zero K)) hn

/-- The target is localized at the actual original product, not an
arbitrary smaller open identified only up to abstract equivalence. -/
omit [CharZero K] in
theorem actualFirstVOldBPv_isLocalization :
    IsLocalization.Away (originalOldVB K * oldVProduct K) (ActualFirstVOldBPv K) :=
  IsLocalization.Away.mul (OldVDense K) (ActualFirstVOldBPv K) (oldVProduct K) (originalOldVB K)

#print axioms actualFirstVOldDense_domain
#print axioms actualFirstVOldBPvRead_injective
#print axioms actualFirstVOldBPv_isLocalization

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
