import D5GeoKMUniversalResidualOldMap

/-! The two mutually inverse maps compare each universal residual pivot on
D(P_v) with the same old dense chart. In particular the actual dense
reading is injective on each whole universal pivot. No completion or
native projective-gluing assertion is made. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [Field K]

local instance residualEquivPivotRing (r : Fin 5) : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)
local instance residualEquivPivotModule (r : Fin 5) : Module (EAt K r) (EAt K r) :=
  @Semiring.toModule (EAt K r) (Ideal.Quotient.semiring (pivotAtIdeal K r))
local instance residualEquivPivotAct (r : Fin 5) : DistribMulAction (EAt K r) (EAt K r) :=
  (residualEquivPivotModule K r).toDistribMulAction
local instance residualEquivOldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance residualEquivOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance residualEquivOldAct : DistribMulAction (OldVChart K) (OldVChart K) :=
  (residualEquivOldModule K).toDistribMulAction

variable [CharZero K]

private theorem residualSigma_den_unit (r : Fin 5) :
    IsUnit (residualDenseSigma K r (eAtCoeff K r (vProduct K))) := by
  rw [residualDenseSigma_C]
  exact IsLocalization.Away.algebraMap_isUnit (S := OldVDense K) (oldVProduct K)

def residualDenseToOld (r : Fin 5) : EAtDense K r →+* OldVDense K :=
  IsLocalization.Away.lift (S := EAtDense K r) (g := residualDenseSigma K r)
    (eAtCoeff K r (vProduct K)) (residualSigma_den_unit K r)
theorem residualDenseToOld_read (r : Fin 5) (a : EAt K r) :
    residualDenseToOld K r (residualOpen K r a) = residualDenseSigma K r a :=
  IsLocalization.Away.lift_eq (S := EAtDense K r) (g := residualDenseSigma K r)
    (eAtCoeff K r (vProduct K)) (residualSigma_den_unit K r) a

theorem residual_dense_to_old_after_back (r : Fin 5) :
    (residualDenseToOld K r).comp (oldDenseToResidualDense K r) = RingHom.id (OldVDense K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldVProduct K))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change residualDenseToOld K r (oldDenseToResidualDense K r (gCoeff K a)) = gCoeff K a
    rw [oldDenseToResidual_C, residualDenseToOld_read, residualDenseSigma_C]
  · intro j
    cases j
    · change residualDenseToOld K r (oldDenseToResidualDense K r (gX K)) = gX K
      rw [oldDenseToResidual_X, residualDenseToOld_read, residualDenseSigma_oldX]
    · change residualDenseToOld K r (oldDenseToResidualDense K r (gY K)) = gY K
      rw [oldDenseToResidual_Y, residualDenseToOld_read, residualDenseSigma_oldY]

private abbrev eP (r : Fin 5) : EAtDense K r := residualOpen K r (pAt K r)
private abbrev eQ (r : Fin 5) : EAtDense K r := residualOpen K r (qAt K r)
private abbrev ePivot (r : Fin 5) : EAtDense K r := residualOpen K r (eAtCoeff K r (ell K r))
private abbrev eTail (r : Fin 5) : EAtDense K r := residualOpen K r (eAtCoeff K r (suffixAt K r))
private abbrev dPivot (r : Fin 5) : OldVDense K := gCoeff K (ell K r)
private abbrev dTail (r : Fin 5) : OldVDense K := gCoeff K (suffixAt K r)

omit [CharZero K] in
private theorem localizedPivotPQ (r : Fin 5) : eP K r * eQ K r = ePivot K r := by
  change residualOpen K r (pAt K r) * residualOpen K r (qAt K r) =
    residualOpen K r (eAtCoeff K r (ell K r))
  rw [← (residualOpen K r).map_mul, universal_residual_pq]
omit [CharZero K] in
private theorem localizedBackY (r : Fin 5) :
    oldDenseToResidualDense K r (gY K) = eQ K r * eTail K r := by
  rw [oldDenseToResidual_Y]
  exact (residualOpen K r).map_mul _ _

private theorem right_unit_cancel {R : Type u} [CommRing R] (x y z zi : R)
    (hz : z * zi = 1) (h : x * z = y * z) : x = y := by
  calc
    x = (x * z) * zi := by rw [mul_assoc, hz, mul_one]
    _ = (y * z) * zi := by rw [h]
    _ = y := by rw [mul_assoc, hz, mul_one]

private theorem localizedBackP (r : Fin 5) :
    oldDenseToResidualDense K r (oldDensePAt K r) = eP K r := by
  have hy : oldDenseToResidualDense K r (gY K) *
      oldDenseToResidualDense K r (gInvY K) = 1 := by
    simpa only [map_mul, map_one]
      using congrArg (oldDenseToResidualDense K r) (universal_w4_old_dense_y_unit K)
  have hp : oldDensePAt K r * gY K = dPivot K r * dTail K r := by
    calc
      _ = (dPivot K r * dTail K r) * (gY K * gInvY K) := by
        change (dPivot K r * dTail K r * gInvY K) * gY K = _
        ac_rfl
      _ = _ := by rw [universal_w4_old_dense_y_unit, mul_one]
  apply right_unit_cancel _ _ _ _ hy
  calc
    _ = oldDenseToResidualDense K r (oldDensePAt K r * gY K) :=
      ((oldDenseToResidualDense K r).map_mul _ _).symm
    _ = oldDenseToResidualDense K r (dPivot K r * dTail K r) :=
      congrArg (oldDenseToResidualDense K r) hp
    _ = ePivot K r * eTail K r := by
      rw [(oldDenseToResidualDense K r).map_mul, oldDenseToResidual_C, oldDenseToResidual_C]
    _ = _ := by rw [localizedBackY, ← mul_assoc, localizedPivotPQ]

omit [CharZero K] in
private theorem localizedBackQ (r : Fin 5) :
    oldDenseToResidualDense K r (oldDenseQAt K r) = eQ K r := by
  have hl : oldDenseToResidualDense K r (dTail K r) *
      oldDenseToResidualDense K r (oldInvSuffix K r) = 1 := by
    simpa only [map_mul, map_one]
      using congrArg (oldDenseToResidualDense K r) (oldSuffixMulInv K r)
  have hq : oldDenseQAt K r * dTail K r = gY K := by
    have h : oldInvSuffix K r * dTail K r = 1 :=
      (mul_comm _ _).trans (oldSuffixMulInv K r)
    change (gY K * oldInvSuffix K r) * dTail K r = _
    rw [mul_assoc, h, mul_one]
  apply right_unit_cancel _ _ _ _ hl
  calc
    _ = oldDenseToResidualDense K r (oldDenseQAt K r * dTail K r) :=
      ((oldDenseToResidualDense K r).map_mul _ _).symm
    _ = oldDenseToResidualDense K r (gY K) := congrArg (oldDenseToResidualDense K r) hq
    _ = _ := by rw [localizedBackY, oldDenseToResidual_C]

theorem residual_old_to_dense_after_back (r : Fin 5) :
    (oldDenseToResidualDense K r).comp (residualDenseToOld K r) = RingHom.id (EAtDense K r) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (eAtCoeff K r (vProduct K)))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change oldDenseToResidualDense K r (residualDenseToOld K r
      (residualOpen K r (eAtCoeff K r a))) = residualOpen K r (eAtCoeff K r a)
    rw [residualDenseToOld_read, residualDenseSigma_C, oldDenseToResidual_C]
  · intro j
    cases j
    · change oldDenseToResidualDense K r (residualDenseToOld K r (eP K r)) = eP K r
      rw [residualDenseToOld_read, residualDenseSigma_P, localizedBackP]
    · change oldDenseToResidualDense K r (residualDenseToOld K r (eQ K r)) = eQ K r
      rw [residualDenseToOld_read, residualDenseSigma_Q, localizedBackQ]

def residual_dense_equiv (r : Fin 5) : EAtDense K r ≃+* OldVDense K :=
  RingEquiv.ofRingHom (residualDenseToOld K r) (oldDenseToResidualDense K r)
    (residual_dense_to_old_after_back K r) (residual_old_to_dense_after_back K r)

theorem residualDenseSigma_injective (r : Fin 5) : Function.Injective (residualDenseSigma K r) := by
  intro a b h
  apply universal_residual_localization_injective K r
  apply (residual_dense_equiv K r).injective
  change residualDenseToOld K r (residualOpen K r a) = residualDenseToOld K r (residualOpen K r b)
  rw [residualDenseToOld_read, residualDenseToOld_read]
  exact h

#print axioms residualDenseToOld
#print axioms residual_dense_to_old_after_back
#print axioms residual_old_to_dense_after_back
#print axioms residual_dense_equiv
#print axioms residualDenseSigma_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
