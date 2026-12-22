import D5GeoKMOldVActualDomain
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! The old v dense graph's actual reciprocal restriction is injective
before restricting or forming any new graph cut. The original U is shown
nonzero in the same OldVDense by the actual common reciprocal model,
and the original whole OldV map has the same schematic density. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance trueOldVOldChartRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance trueOldVOldChartModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance trueOldVOldChartAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (trueOldVOldChartModule K).toDistribMulAction

private theorem originalWholeOldVDense_nontrivial : Nontrivial (OldVDense K) := by
  letI : IsDomain (OldVChart K) := actual_universal_oldV_domain K
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have h' : oldVOpen K 0 = oldVOpen K 1 := by rw [map_zero, map_one, h]
  exact zero_ne_one (oldUniversal_vProduct_localization_injective K h')

private theorem originalWholeOldVPv_ne_zero : oldVProduct K ≠ 0 := by
  letI : Nontrivial (OldVDense K) := originalWholeOldVDense_nontrivial K
  have h : IsUnit (oldVOpen K (oldVProduct K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := OldVDense K) (oldVProduct K)
  intro he
  have hz : oldVOpen K (oldVProduct K) = 0 :=
    (congrArg (oldVOpen K) he).trans (oldVOpen K).map_zero
  exact h.ne_zero hz

theorem originalWholeOldVDense_isDomain : IsDomain (OldVDense K) := by
  letI : IsDomain (OldVChart K) := actual_universal_oldV_domain K
  have h : Submonoid.powers (oldVProduct K) ≤ nonZeroDivisors (OldVChart K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalWholeOldVPv_ne_zero K))
  exact IsLocalization.isDomain_localization h

private theorem originalOldCommon_zero_ne_one : (0 : OldVDenseU K) ≠ 1 := by
  letI : IsDomain (OldUBasePuH K) := oldUBasePuH_isDomain K
  intro h
  have h' := congrArg (exactReciprocalSixthCommonEquiv K).symm h
  rw [map_zero, map_one] at h'
  have h'' : oldUPrincipalVRead K 0 = oldUPrincipalVRead K 1 := by rw [map_zero, map_one, h']
  have hz := congrArg (oldUPuEliminationEquiv K) (oldUPrincipalVRead_injective K h'')
  rw [map_zero, map_one] at hz
  exact zero_ne_one hz

theorem originalOldVDenseU_localizer_ne_zero : gCoeff K (MvPolynomial.X none) ≠ 0 := by
  intro h
  have hu : exactOldVDenseU_U K = 0 :=
    (congrArg (exactOldVDenseURead K) h).trans (exactOldVDenseURead K).map_zero
  have he := exactOldVDenseU_UV K
  rw [hu, zero_mul] at he
  exact originalOldCommon_zero_ne_one K he

theorem originalOldVDenseURead_injective : Function.Injective (exactOldVDenseURead K) := by
  letI : IsDomain (OldVDense K) := originalWholeOldVDense_isDomain K
  have h : Submonoid.powers (gCoeff K (MvPolynomial.X none)) ≤ nonZeroDivisors (OldVDense K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalOldVDenseU_localizer_ne_zero K))
  exact IsLocalization.injective (S := OldVDenseU K) h

def originalWholeVToPvU : OldVChart K →+* OldVDenseU K := (exactOldVDenseURead K).comp (oldVOpen K)

theorem originalWholeVToPvU_injective : Function.Injective (originalWholeVToPvU K) :=
  (originalOldVDenseURead_injective K).comp (oldUniversal_vProduct_localization_injective K)

#print axioms originalWholeOldVDense_isDomain
#print axioms originalOldVDenseU_localizer_ne_zero
#print axioms originalOldVDenseURead_injective
#print axioms originalWholeVToPvU_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
