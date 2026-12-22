import D5ActualOriginalCommonOffPoint
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! The dense ring of the actual old 32-chart schematic graph is a
domain. Use the two actual one-point denominator reads on the old
chart and its verified reciprocal to that very OldVDenseU. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem originalOldPuH_ne_zero : oldUPu K * oldUH K ≠ 0 := by
  intro h
  have hz := congrArg (originalCommonOffBase K) h
  rw [map_mul, originalCommonOffBase_Pu, originalCommonOffBase_H, one_mul, map_zero] at hz
  exact two_ne_zero hz

theorem originalOldPu_isDomain : IsDomain (OldUPrincipal K) := by
  letI : IsDomain (OldUBase K) := inferInstanceAs (IsDomain (MvPolynomial OldUParam K))
  have hp : Submonoid.powers (oldUPu K * oldUH K) ≤ nonZeroDivisors (OldUBase K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalOldPuH_ne_zero K))
  letI : IsDomain (OldUBasePuH K) := IsLocalization.isDomain_localization hp
  exact (oldUPuEliminationEquiv K).toMulEquiv.isDomain (OldUBasePuH K)

private theorem originalOldPu_V_ne_zero : oldUBaseToPu K (oldUV K) ≠ 0 := by
  intro h
  have hz := congrArg (originalCommonOffPu K) h
  rw [originalCommonOffPu_read, originalCommonOffBase_V, map_zero] at hz
  exact one_ne_zero hz

theorem originalOldPuV_isDomain : IsDomain (OldUPrincipalV K) := by
  letI : IsDomain (OldUPrincipal K) := originalOldPu_isDomain K
  have hp : Submonoid.powers (oldUBaseToPu K (oldUV K)) ≤ nonZeroDivisors (OldUPrincipal K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalOldPu_V_ne_zero K))
  exact IsLocalization.isDomain_localization hp

theorem originalOldDenseU_isDomain : IsDomain (OldVDenseU K) := by
  letI : IsDomain (OldUPrincipalV K) := originalOldPuV_isDomain K
  exact (exactReciprocalSixthCommonEquiv K).symm.toMulEquiv.isDomain (OldUPrincipalV K)

#print axioms originalOldPu_isDomain
#print axioms originalOldPuV_isDomain
#print axioms originalOldDenseU_isDomain
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
