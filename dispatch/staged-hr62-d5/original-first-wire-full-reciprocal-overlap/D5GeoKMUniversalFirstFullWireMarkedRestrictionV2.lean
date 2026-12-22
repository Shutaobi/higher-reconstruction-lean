import D5GeoKMUniversalFirstFullWireMarkedOpen

/-!
Restrict the actual full first reciprocal isomorphism to the genuine
marked open shared by the sixth chart and the old residual charts.
Its P_u and P_v localizers differ by the unit V^5 in the full overlap,
so the comparison is a restriction of the same original first map,
not another abstract dense identification.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u

section UnitMultipliedLocalizer
variable {R T : Type u} [CommRing R] [CommRing T]
variable (e : R ≃+* T) (r : R) (t u₀ : T) (hu : IsUnit u₀) (he : e r = u₀ * t)

private def unitShiftForwardBase : R →+* Localization.Away t :=
  (algebraMap T (Localization.Away t)).comp e.toRingHom

private theorem unitShiftForwardBase_unit :
    IsUnit (unitShiftForwardBase e t r) := by
  change IsUnit (algebraMap T (Localization.Away t) (e r))
  rw [he, map_mul]
  exact (IsUnit.map (algebraMap T (Localization.Away t)) hu).mul
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t)

private def unitShiftForward : Localization.Away r →+* Localization.Away t :=
  IsLocalization.Away.lift (S := Localization.Away r) (g := unitShiftForwardBase e t)
    r (unitShiftForwardBase_unit e r t u₀ hu he)

private theorem unitShiftForward_read (a : R) :
    unitShiftForward e r t u₀ hu he (algebraMap R (Localization.Away r) a) =
      algebraMap T (Localization.Away t) (e a) :=
  IsLocalization.Away.lift_eq (S := Localization.Away r) (g := unitShiftForwardBase e t)
    r (unitShiftForwardBase_unit e r t u₀ hu he) a

private def unitShiftBackwardBase : T →+* Localization.Away r :=
  (algebraMap R (Localization.Away r)).comp e.symm.toRingHom

private theorem unitShiftBackward_coeff :
    e.symm t = e.symm (↑hu.unit⁻¹) * r := by
  apply e.injective
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, he, ← mul_assoc]
  have hh : (↑hu.unit⁻¹ : T) * u₀ = 1 := by
    rw [← hu.unit_spec]
    simp
  rw [hh, one_mul]

private theorem unitShiftBackwardBase_unit :
    IsUnit (unitShiftBackwardBase e r t) := by
  change IsUnit (algebraMap R (Localization.Away r) (e.symm t))
  rw [unitShiftBackward_coeff e r t u₀ hu he, map_mul]
  exact (IsUnit.map ((algebraMap R (Localization.Away r)).comp e.symm.toRingHom)
      (hu.unit⁻¹).isUnit).mul (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r)

private def unitShiftBackward : Localization.Away t →+* Localization.Away r :=
  IsLocalization.Away.lift (S := Localization.Away t) (g := unitShiftBackwardBase e r)
    t (unitShiftBackwardBase_unit e r t u₀ hu he)

private theorem unitShiftBackward_read (a : T) :
    unitShiftBackward e r t u₀ hu he (algebraMap T (Localization.Away t) a) =
      algebraMap R (Localization.Away r) (e.symm a) :=
  IsLocalization.Away.lift_eq (S := Localization.Away t) (g := unitShiftBackwardBase e r)
    t (unitShiftBackwardBase_unit e r t u₀ hu he) a

private theorem unitShiftBackward_after_forward :
    (unitShiftBackward e r t u₀ hu he).comp (unitShiftForward e r t u₀ hu he) =
      RingHom.id (Localization.Away r) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  ext a
  change unitShiftBackward e r t u₀ hu he
    (unitShiftForward e r t u₀ hu he (algebraMap R (Localization.Away r) a)) =
      algebraMap R (Localization.Away r) a
  rw [unitShiftForward_read, unitShiftBackward_read, e.symm_apply_apply]

private theorem unitShiftForward_after_backward :
    (unitShiftForward e r t u₀ hu he).comp (unitShiftBackward e r t u₀ hu he) =
      RingHom.id (Localization.Away t) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext a
  change unitShiftForward e r t u₀ hu he
    (unitShiftBackward e r t u₀ hu he (algebraMap T (Localization.Away t) a)) =
      algebraMap T (Localization.Away t) a
  rw [unitShiftBackward_read, unitShiftForward_read, e.apply_symm_apply]

private def unitShiftEquiv : Localization.Away r ≃+* Localization.Away t :=
  RingEquiv.ofRingHom (unitShiftForward e r t u₀ hu he) (unitShiftBackward e r t u₀ hu he)
    (unitShiftForward_after_backward e r t u₀ hu he) (unitShiftBackward_after_forward e r t u₀ hu he)

private theorem unitShiftEquiv_read (a : R) :
    unitShiftEquiv e r t u₀ hu he (algebraMap R (Localization.Away r) a) =
      algebraMap T (Localization.Away t) (e a) := unitShiftForward_read e r t u₀ hu he a
end UnitMultipliedLocalizer

variable (K : Type u) [Field K]

def fullFirstU_markedPu : FullFirstUReciprocal K := fullFirstURawRead K (MvPolynomial.C (oldUPu K))
def fullFirstV_markedPv : FullFirstVReciprocal K :=
  fullFirstVRawRead K (MvPolynomial.C (firstVParamProduct K))

abbrev FullFirstUMarkedCommon := Localization.Away (fullFirstU_markedPu K)
abbrev FullFirstVMarkedCommon := Localization.Away (fullFirstV_markedPv K)

private theorem fullFirstV_inverse_fifth_unit : IsUnit (fullFirstVInverse K ^ 5) :=
  (isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (fullFirstV_mul_inverse K))).pow 5

/-- Exact restriction of the full original reciprocal overlap. -/
def actualFirstMarkedReciprocalRestriction : FullFirstUMarkedCommon K ≃+* FullFirstVMarkedCommon K :=
  unitShiftEquiv (actualFirstFullWireOverlapEquiv K) (fullFirstU_markedPu K) (fullFirstV_markedPv K)
    (fullFirstVInverse K ^ 5) (fullFirstV_inverse_fifth_unit K) (actualFirstFullWireOverlapEquiv_Pu K)

/-- The restriction reads a section by the commuting square with the
unlocalized full first reciprocal map. -/
theorem actualFirstMarkedReciprocalRestriction_read (x : FullFirstUReciprocal K) :
    actualFirstMarkedReciprocalRestriction K
        (algebraMap (FullFirstUReciprocal K) (FullFirstUMarkedCommon K) x) =
      algebraMap (FullFirstVReciprocal K) (FullFirstVMarkedCommon K)
        (actualFirstFullWireOverlapEquiv K x) :=
  unitShiftEquiv_read (actualFirstFullWireOverlapEquiv K) (fullFirstU_markedPu K) (fullFirstV_markedPv K)
    (fullFirstVInverse K ^ 5) (fullFirstV_inverse_fifth_unit K) (actualFirstFullWireOverlapEquiv_Pu K) x

#print axioms actualFirstMarkedReciprocalRestriction
#print axioms actualFirstMarkedReciprocalRestriction_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
