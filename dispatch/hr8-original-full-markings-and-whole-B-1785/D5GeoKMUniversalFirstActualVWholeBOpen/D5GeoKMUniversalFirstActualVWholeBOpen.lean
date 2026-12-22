import D5GeoKMOldVActualDomain
import D5GeoKMUniversalFirstActualOldBNonzero

/-! Schematic density of the *whole* original v=1 chart's D(B).
The computation after inverting P_v is used only to witness B ≠ 0
before localization. The map proved injective in this module inverts
only the original B, not P_v, U, or any projective tail. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K]

abbrev OldVPrincipalB := Localization.Away (originalOldVB K)
def oldVPrincipalBRead : OldVChart K →+* OldVPrincipalB K := algebraMap _ _

variable [CharZero K]

theorem originalWholeOldV_B_ne_zero : originalOldVB K ≠ 0 := by
  intro h
  apply oldVDense_actual_B_ne_zero K
  rw [h, map_zero]

theorem originalWholeOldV_B_open_injective : Function.Injective (oldVPrincipalBRead K) := by
  intro a b hab
  letI : IsDomain (OldVChart K) := actual_universal_oldV_domain K
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := OldVPrincipalB K) (originalOldVB K) hab
  exact mul_left_cancel₀ (pow_ne_zero n (originalWholeOldV_B_ne_zero K)) hn

#print axioms originalWholeOldV_B_ne_zero
#print axioms originalWholeOldV_B_open_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
