import D5GeoKMUniversalFirstFullWireNormalizedOverlap
import D5GeoKMUniversalSixthActualReciprocalMaps
import D5GeoKMOldVActualDomain

/-! The true whole first u-wire reciprocal open D(V) is a domain, via the
existing full normalized original u/v equivalence. Its original P_u is
nonzero, witnessed by the map into the already proved nontrivial common
ring. This supplies regularity on the whole D(V), not just after assuming
one was already in D(P_u V), and does not commute a closure with base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance wholeCommonOldVRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance wholeCommonOldVModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance wholeCommonOldVAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (wholeCommonOldVModule K).toDistribMulAction

private theorem wholeOldUCommon_zero_ne_one : (0 : OldUPrincipalV K) ≠ 1 := by
  letI : IsDomain (OldUBasePuH K) := oldUBasePuH_isDomain K
  intro h
  have hh : oldUPrincipalVRead K 0 = oldUPrincipalVRead K 1 := by rw [map_zero, map_one, h]
  have h0 := congrArg (oldUPuEliminationEquiv K) (oldUPrincipalVRead_injective K hh)
  rw [map_zero, map_one] at h0
  exact zero_ne_one h0

private theorem wholeOldUCommon_nontrivial : Nontrivial (OldUPrincipalV K) :=
  ⟨⟨0, 1, wholeOldUCommon_zero_ne_one K⟩⟩

private theorem originalOldVU_ne_zero_through_common : originalOldVU K ≠ 0 := by
  letI : Nontrivial (OldUPrincipalV K) := wholeOldUCommon_nontrivial K
  have h : IsUnit (universalOldVToSixth K (originalOldVU K)) := by
    change IsUnit (universalOldVToSixth K (oldVCoeff K (MvPolynomial.X none)))
    rw [universalOldVToSixth_C, universalOldVCartanToSixth_U]
    exact universalSixthCommon_unit_U K
  intro he
  rw [he, map_zero] at h
  exact h.ne_zero rfl

private theorem originalWholeVReciprocal_isDomain : IsDomain (FullFirstOldVReciprocal K) := by
  letI : IsDomain (OldVChart K) := actual_universal_oldV_domain K
  have h : Submonoid.powers (originalOldVU K) ≤ nonZeroDivisors (OldVChart K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalOldVU_ne_zero_through_common K))
  exact IsLocalization.isDomain_localization h

theorem originalWholeUReciprocal_isDomain : IsDomain (FullFirstOldUReciprocal K) := by
  letI : IsDomain (FullFirstOldVReciprocal K) := originalWholeVReciprocal_isDomain K
  exact (actualFirstNormalizedReciprocalEquiv K).toMulEquiv.isDomain (FullFirstOldVReciprocal K)

def originalWholeUToPuV : OldUChart K →+* OldUPrincipalV K :=
  (oldUPrincipalVRead K).comp (oldUPrincipalRead K)

omit [CharZero K] in
private theorem originalWholeUV_image_unit :
    IsUnit (originalWholeUToPuV K (oldUCoeff K (oldUV K))) :=
  universalSixthCommon_unit_V K

def originalWholeUReciprocalToPuV : FullFirstOldUReciprocal K →+* OldUPrincipalV K :=
  IsLocalization.Away.lift (S := FullFirstOldUReciprocal K) (g := originalWholeUToPuV K)
    (oldUCoeff K (oldUV K)) (originalWholeUV_image_unit K)

omit [CharZero K] in
theorem originalWholeUReciprocalToPuV_read (a : OldUChart K) :
    originalWholeUReciprocalToPuV K (algebraMap (OldUChart K) (FullFirstOldUReciprocal K) a) =
      originalWholeUToPuV K a :=
  IsLocalization.Away.lift_eq (S := FullFirstOldUReciprocal K) (g := originalWholeUToPuV K)
    (oldUCoeff K (oldUV K)) (originalWholeUV_image_unit K) a

def originalWholeUReciprocalPu : FullFirstOldUReciprocal K :=
  algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUCoeff K (oldUPu K))

theorem originalWholeUReciprocalPu_ne_zero : originalWholeUReciprocalPu K ≠ 0 := by
  letI : Nontrivial (OldUPrincipalV K) := wholeOldUCommon_nontrivial K
  have h : IsUnit (originalWholeUReciprocalToPuV K (originalWholeUReciprocalPu K)) := by
    rw [originalWholeUReciprocalPu, originalWholeUReciprocalToPuV_read]
    change IsUnit (oldUPrincipalVRead K (oldUPrincipalRead K (oldUCoeff K (oldUPu K))))
    exact IsUnit.map (oldUPrincipalVRead K)
      (IsLocalization.Away.algebraMap_isUnit (S := OldUPrincipal K) (oldUCoeff K (oldUPu K)))
  intro he
  rw [he, map_zero] at h
  exact h.ne_zero rfl

abbrev OriginalWholeUReciprocalThenPu := Localization.Away (originalWholeUReciprocalPu K)

def originalWholeUReciprocalThenPuRead : FullFirstOldUReciprocal K →+* OriginalWholeUReciprocalThenPu K :=
  algebraMap _ _

theorem originalWholeUReciprocalThenPuRead_injective :
    Function.Injective (originalWholeUReciprocalThenPuRead K) := by
  letI : IsDomain (FullFirstOldUReciprocal K) := originalWholeUReciprocal_isDomain K
  have h : Submonoid.powers (originalWholeUReciprocalPu K) ≤ nonZeroDivisors (FullFirstOldUReciprocal K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalWholeUReciprocalPu_ne_zero K))
  exact IsLocalization.injective (S := OriginalWholeUReciprocalThenPu K) h

#print axioms originalWholeUReciprocal_isDomain
#print axioms originalWholeUReciprocalToPuV_read
#print axioms originalWholeUReciprocalPu_ne_zero
#print axioms originalWholeUReciprocalThenPuRead_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
