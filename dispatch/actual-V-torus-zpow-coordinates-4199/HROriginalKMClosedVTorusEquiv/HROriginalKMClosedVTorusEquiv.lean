import HROriginalKMClosedVTorusCoordinates

/-! The true nonreduced V pivot hypersurface, restricted to the same
old v nonzero open, is the one-dimensional torus. The proof uses
both retained wire equations and no flatness of that restriction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] (r : Fin 5)

abbrev ClosedVDoubleQuot := ClosedVPivotPoly K ⧸ closedVDoubleEquationIdeal r (closedVp K) (closedVq K)

def closedVDoubleMk : ClosedVPivotPoly K →+* ClosedVDoubleQuot K r := Ideal.Quotient.mk _

abbrev ClosedVActualTorus := Localization.Away (closedVDoubleMk K r (closedVv K))

def closedVActualTorusRead : ClosedVPivotPoly K →+* ClosedVActualTorus K r :=
  (algebraMap (ClosedVDoubleQuot K r) (ClosedVActualTorus K r)).comp (closedVDoubleMk K r)

private def closedVDoubleToTorus : ClosedVDoubleQuot K r →+* ClosedVReferenceTorus K :=
  Ideal.Quotient.lift _ (closedVToTorusPoly K r)
    (fun _ h => RingHom.mem_ker.mp (closedVToTorusPoly_kills K r h))

private theorem closedVDoubleToTorus_unit :
    IsUnit (closedVDoubleToTorus K r (closedVDoubleMk K r (closedVv K))) := by
  change IsUnit (closedVToTorusPoly K r (closedVv K))
  rw [closedVToTorusPoly_v]
  exact IsLocalization.Away.algebraMap_isUnit (S := ClosedVReferenceTorus K) Polynomial.X

def closedVActualToReferenceTorus : ClosedVActualTorus K r →+* ClosedVReferenceTorus K :=
  IsLocalization.Away.lift (closedVDoubleMk K r (closedVv K)) (closedVDoubleToTorus_unit K r)

theorem closedVActualToReferenceTorus_read (z : ClosedVPivotPoly K) :
    closedVActualToReferenceTorus K r (closedVActualTorusRead K r z) = closedVToTorusPoly K r z :=
  IsLocalization.Away.lift_eq (closedVDoubleMk K r (closedVv K)) (closedVDoubleToTorus_unit K r)
    (closedVDoubleMk K r z)

private def referenceTorusPolyToActual : Polynomial K →+* ClosedVActualTorus K r :=
  Polynomial.eval₂RingHom ((closedVActualTorusRead K r).comp MvPolynomial.C)
    (closedVActualTorusRead K r (closedVv K))

private theorem referenceTorusPolyToActual_C (a : K) :
    referenceTorusPolyToActual K r (Polynomial.C a) = closedVActualTorusRead K r (MvPolynomial.C a) := by
  simp only [referenceTorusPolyToActual, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]

private theorem referenceTorusPolyToActual_X :
    referenceTorusPolyToActual K r Polynomial.X = closedVActualTorusRead K r (closedVv K) := by
  simp only [referenceTorusPolyToActual, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem referenceTorusPolyToActual_unit :
    IsUnit (referenceTorusPolyToActual K r Polynomial.X) := by
  rw [referenceTorusPolyToActual_X]
  exact IsLocalization.Away.algebraMap_isUnit (S := ClosedVActualTorus K r) (closedVDoubleMk K r (closedVv K))

def closedVReferenceToActualTorus : ClosedVReferenceTorus K →+* ClosedVActualTorus K r :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial K) (referenceTorusPolyToActual_unit K r)

theorem closedVReferenceToActualTorus_read (z : Polynomial K) :
    closedVReferenceToActualTorus K r (closedVReferenceRead K z) = referenceTorusPolyToActual K r z :=
  IsLocalization.Away.lift_eq _ (referenceTorusPolyToActual_unit K r) z

private theorem closedVActualTorus_q_equation :
    closedVActualTorusRead K r (closedVq K) *
      closedVActualTorusRead K r (closedVv K) ^ (4-r.val) =
      closedVActualTorusRead K r (closedVv K) ^ 2 := by
  have h : closedVq K * closedVv K ^ (4-r.val) - closedVv K ^ 2 ∈
      closedVDoubleEquationIdeal r (closedVp K) (closedVq K) := Ideal.subset_span (Set.mem_insert _ _)
  have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  have w := congrArg (algebraMap (ClosedVDoubleQuot K r) (ClosedVActualTorus K r)) h0
  change closedVActualTorusRead K r (closedVq K * closedVv K ^ (4-r.val) - closedVv K ^ 2) =
    algebraMap (ClosedVDoubleQuot K r) (ClosedVActualTorus K r) 0 at w
  rw [map_zero, map_sub, map_mul, map_pow, map_pow] at w
  exact sub_eq_zero.mp w

private theorem closedVActualTorus_p_equation :
    closedVActualTorusRead K r (closedVp K) *
      closedVActualTorusRead K r (closedVv K) ^ r.val =
      closedVActualTorusRead K r (closedVv K) ^ 3 := by
  have h : closedVp K * closedVv K ^ r.val - closedVv K ^ 3 ∈
      closedVDoubleEquationIdeal r (closedVp K) (closedVq K) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  have w := congrArg (algebraMap (ClosedVDoubleQuot K r) (ClosedVActualTorus K r)) h0
  change closedVActualTorusRead K r (closedVp K * closedVv K ^ r.val - closedVv K ^ 3) =
    algebraMap (ClosedVDoubleQuot K r) (ClosedVActualTorus K r) 0 at w
  rw [map_zero, map_sub, map_mul, map_pow, map_pow] at w
  exact sub_eq_zero.mp w

private theorem closedVReference_inverseX :
    closedVReferenceToActualTorus K r (closedVReferenceCoord K) =
      closedVActualTorusRead K r (closedVv K) := by
  rw [closedVReferenceCoord, closedVReferenceToActualTorus_read, referenceTorusPolyToActual_X]

private theorem closedVActual_inverseP :
    closedVReferenceToActualTorus K r (closedVReferenceP K r) = closedVActualTorusRead K r (closedVp K) := by
  have hu : IsUnit (closedVActualTorusRead K r (closedVv K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := ClosedVActualTorus K r) (closedVDoubleMk K r (closedVv K))
  apply (hu.pow r.val).mul_right_inj.mp
  have h := congrArg (closedVReferenceToActualTorus K r) (closedVReference_p_equation K r)
  rw [map_mul, map_pow, map_pow, closedVReference_inverseX] at h
  exact h.trans (closedVActualTorus_p_equation K r).symm

private theorem closedVActual_inverseQ :
    closedVReferenceToActualTorus K r (closedVReferenceQ K r) = closedVActualTorusRead K r (closedVq K) := by
  have hu : IsUnit (closedVActualTorusRead K r (closedVv K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := ClosedVActualTorus K r) (closedVDoubleMk K r (closedVv K))
  apply (hu.pow (4-r.val)).mul_right_inj.mp
  have h := congrArg (closedVReferenceToActualTorus K r) (closedVReference_q_equation K r)
  rw [map_mul, map_pow, map_pow, closedVReference_inverseX] at h
  exact h.trans (closedVActualTorus_q_equation K r).symm

def closedVActualTorusEquiv : ClosedVActualTorus K r ≃+* ClosedVReferenceTorus K :=
  RingEquiv.ofRingHom (closedVActualToReferenceTorus K r) (closedVReferenceToActualTorus K r)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
      apply Polynomial.ringHom_ext
      · intro a
        change closedVActualToReferenceTorus K r (closedVReferenceToActualTorus K r
          (closedVReferenceRead K (Polynomial.C a))) = _
        rw [closedVReferenceToActualTorus_read, referenceTorusPolyToActual_C,
          closedVActualToReferenceTorus_read, closedVToTorusPoly_C]
        rfl
      · change closedVActualToReferenceTorus K r (closedVReferenceToActualTorus K r (closedVReferenceCoord K)) = _
        rw [closedVReference_inverseX, closedVActualToReferenceTorus_read, closedVToTorusPoly_v]
        rfl)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (closedVDoubleMk K r (closedVv K)))
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change closedVReferenceToActualTorus K r
          (closedVActualToReferenceTorus K r (closedVActualTorusRead K r (MvPolynomial.C a))) = _
        rw [closedVActualToReferenceTorus_read, closedVToTorusPoly_C,
          closedVReferenceToActualTorus_read, referenceTorusPolyToActual_C]
        rfl
      · intro j
        cases j
        · change closedVReferenceToActualTorus K r
            (closedVActualToReferenceTorus K r (closedVActualTorusRead K r (closedVp K))) = _
          rw [closedVActualToReferenceTorus_read, closedVToTorusPoly_p, closedVActual_inverseP]
          rfl
        · change closedVReferenceToActualTorus K r
            (closedVActualToReferenceTorus K r (closedVActualTorusRead K r (closedVq K))) = _
          rw [closedVActualToReferenceTorus_read, closedVToTorusPoly_q, closedVActual_inverseQ]
          rfl)

theorem closedVActualTorusEquiv_read (z : ClosedVPivotPoly K) :
    closedVActualTorusEquiv K r (closedVActualTorusRead K r z) = closedVToTorusPoly K r z :=
  closedVActualToReferenceTorus_read K r z

#print axioms closedVActualToReferenceTorus_read
#print axioms closedVReferenceToActualTorus_read
#print axioms closedVActualTorusEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
