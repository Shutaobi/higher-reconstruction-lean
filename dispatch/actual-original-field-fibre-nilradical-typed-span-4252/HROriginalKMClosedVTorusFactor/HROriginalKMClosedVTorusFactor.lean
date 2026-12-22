import HROriginalKMClosedVTorusEquiv

/-! The torus component of a pivot whose additional component is a
coordinate axis. This compares the actual quotient by its primitive
binomial factor to the already identified literal D(v). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] (r : Fin 5) (b c : ClosedVPivotPoly K)

abbrev ClosedVTorusFactorQuot := ClosedVPivotPoly K ⧸ Ideal.span {b}

def closedVTorusFactorMk : ClosedVPivotPoly K →+* ClosedVTorusFactorQuot K b := Ideal.Quotient.mk _

variable (h : closedVPrincipalEquation r (closedVp K) (closedVq K) = c * b)

include h in
private theorem closedVDoubleToFactor_kills :
    closedVDoubleEquationIdeal r (closedVp K) (closedVq K) ≤ RingHom.ker (closedVTorusFactorMk K b) := by
  rw [closedVDoubleEquationIdeal_eq_principal, closedVTorusFactorMk, Ideal.mk_ker, h]
  exact Ideal.span_le.mpr (fun z hz => by
    rw [Set.mem_singleton_iff.mp hz]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton b)))

private def closedVDoubleToFactor : ClosedVDoubleQuot K r →+* ClosedVTorusFactorQuot K b :=
  Ideal.Quotient.lift _ (closedVTorusFactorMk K b)
    (fun _ hx => RingHom.mem_ker.mp (closedVDoubleToFactor_kills K r b c h hx))

variable (hv : IsUnit (closedVTorusFactorMk K b (closedVv K)))

private def closedVTorusToFactor : ClosedVActualTorus K r →+* ClosedVTorusFactorQuot K b :=
  IsLocalization.Away.lift (g := closedVDoubleToFactor K r b c h) (closedVDoubleMk K r (closedVv K)) hv

private theorem closedVTorusToFactor_read (x : ClosedVPivotPoly K) :
    closedVTorusToFactor K r b c h hv (closedVActualTorusRead K r x) = closedVTorusFactorMk K b x :=
  IsLocalization.Away.lift_eq (g := closedVDoubleToFactor K r b c h)
    (closedVDoubleMk K r (closedVv K)) hv (closedVDoubleMk K r x)

variable (hc : c ∣ closedVv K ^ 2)

include h hc in
private theorem closedVFactor_isKilled :
    closedVActualTorusRead K r b = 0 := by
  have hg : closedVPrincipalEquation r (closedVp K) (closedVq K) ∈
      closedVDoubleEquationIdeal r (closedVp K) (closedVq K) := by
    rw [closedVDoubleEquationIdeal_eq_principal]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hm : closedVDoubleMk K r (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hg
  have ht := congrArg (algebraMap (ClosedVDoubleQuot K r) (ClosedVActualTorus K r)) hm
  change closedVActualTorusRead K r (closedVPrincipalEquation r (closedVp K) (closedVq K)) = _ at ht
  rw [map_zero, h, map_mul] at ht
  have hU : IsUnit (closedVActualTorusRead K r (closedVv K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := ClosedVActualTorus K r) (closedVDoubleMk K r (closedVv K))
  have hU₂ : IsUnit (closedVActualTorusRead K r (closedVv K ^ 2)) := by
    rw [map_pow]
    exact hU.pow 2
  have hC := isUnit_of_dvd_unit (map_dvd (closedVActualTorusRead K r) hc) hU₂
  exact hC.mul_right_inj.mp (ht.trans (mul_zero _).symm)

include h hc in
private theorem closedVFactorToTorus_kills : Ideal.span {b} ≤ RingHom.ker (closedVActualTorusRead K r) := by
  apply Ideal.span_le.mpr
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact RingHom.mem_ker.mpr (closedVFactor_isKilled K r b c h hc)

private def closedVFactorToTorus : ClosedVTorusFactorQuot K b →+* ClosedVActualTorus K r :=
  Ideal.Quotient.lift _ (closedVActualTorusRead K r)
    (fun x hx => RingHom.mem_ker.mp (closedVFactorToTorus_kills K r b c h hc hx))

private theorem closedVFactorToTorus_read (x : ClosedVPivotPoly K) :
    closedVFactorToTorus K r b c h hc (closedVTorusFactorMk K b x) = closedVActualTorusRead K r x := rfl

def closedVFactorTorusEquiv : ClosedVTorusFactorQuot K b ≃+* ClosedVActualTorus K r :=
  RingEquiv.ofRingHom (closedVFactorToTorus K r b c h hc) (closedVTorusToFactor K r b c h hv)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (closedVDoubleMk K r (closedVv K)))
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro x
      change closedVFactorToTorus K r b c h hc (closedVTorusToFactor K r b c h hv
        (closedVActualTorusRead K r x)) = closedVActualTorusRead K r x
      rw [closedVTorusToFactor_read, closedVFactorToTorus_read])
    (by
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro x
      change closedVTorusToFactor K r b c h hv
        (closedVFactorToTorus K r b c h hc (closedVTorusFactorMk K b x)) = closedVTorusFactorMk K b x
      rw [closedVFactorToTorus_read, closedVTorusToFactor_read])

theorem closedVFactorTorusEquiv_read (x : ClosedVPivotPoly K) :
    closedVFactorTorusEquiv K r b c h hv hc (closedVTorusFactorMk K b x) = closedVActualTorusRead K r x :=
  rfl

include h hv hc in
theorem closedVFactor_prime : (Ideal.span {b}).IsPrime := by
  letI : IsDomain (ClosedVReferenceTorus K) := closedVReferenceTorus_domain K
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (((closedVFactorTorusEquiv K r b c h hv hc).trans (closedVActualTorusEquiv K r)).toMulEquiv.isDomain _)

#print axioms closedVFactorTorusEquiv_read
#print axioms closedVFactor_prime
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
