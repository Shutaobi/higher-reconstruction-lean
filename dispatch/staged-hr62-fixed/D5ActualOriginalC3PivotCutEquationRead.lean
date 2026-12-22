import HROriginalKMClosedVActualReducedBranchReads

/-! The transverse cut q₂ = 2 on the original middle residual V chart.
The direction q₂ is not chosen abstractly: the cut first reads the
literal old EAt generators through their checked Cartan-zero map.
On the original nilpotent fibre the middle equation is carried to
a unit times p₂², not to its radical. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

def originalC3OldPivotCutMark : EAt K (2 : Fin 5) :=
  qAt K 2 - eAtCoeff K 2 (MvPolynomial.C (2 : K))

def originalC3OldPivotCutRead : EAt K (2 : Fin 5) →+* Polynomial K :=
  (closedVAxisRead K true 2).comp (closedVPivotSpecialize K 2)

theorem originalC3OldPivotCutMark_central :
    closedVPivotSpecialize K 2 (originalC3OldPivotCutMark K) = closedVAxisMark K true 2 := by
  change closedVPivotSpecialize K 2
    (eAtMk K 2 (MvPolynomial.X true) - eAtCoeff K 2 (MvPolynomial.C (2 : K))) =
    MvPolynomial.X true - MvPolynomial.C (2 : K)
  rw [map_sub, closedVPivotSpecialize_PQ, closedVPivotSpecialize_ground]

theorem originalC3OldPivotCutRead_p :
    originalC3OldPivotCutRead K (pAt K 2) = Polynomial.X := by
  change closedVAxisRead K true 2 (closedVPivotSpecialize K 2 (eAtMk K 2 (MvPolynomial.X false))) = _
  rw [closedVPivotSpecialize_PQ]
  exact closedVAxisRead_other K true 2

theorem originalC3OldPivotCutRead_q :
    originalC3OldPivotCutRead K (qAt K 2) = Polynomial.C (2 : K) := by
  change closedVAxisRead K true 2 (closedVPivotSpecialize K 2 (eAtMk K 2 (MvPolynomial.X true))) = _
  rw [closedVPivotSpecialize_PQ, closedVAxisRead_selected]

theorem originalC3OldPivotCutRead_b (j : Fin 5) :
    originalC3OldPivotCutRead K (closedVb K 2 j) = 0 := by
  change closedVAxisRead K true 2 (closedVPivotSpecialize K 2 (closedVb K 2 j)) = 0
  rw [closedVPivotSpecialize_b, map_zero]

theorem originalC3ClosedPivotCutRead_equation :
    closedVAxisRead K true 2 (closedVPrincipalEquation 2 (closedVp K) (closedVq K)) =
      (Polynomial.X : Polynomial K)^2 * Polynomial.C (4 : K) := by
  have hp : closedVAxisRead K true 2 (closedVp K) = Polynomial.X :=
    closedVAxisRead_other K true 2
  have hq : closedVAxisRead K true 2 (closedVq K) = Polynomial.C (2 : K) :=
    closedVAxisRead_selected K true 2
  have hc : Polynomial.C (2 : K)^2 * (Polynomial.C (2 : K) - 1) = Polynomial.C (4 : K) := by
    have hnum : (2 : K)^2 * (2 - 1) = 4 := by ring
    simpa only [map_mul, map_pow, map_sub, map_one] using
      congrArg (Polynomial.C : K →+* Polynomial K) hnum
  change closedVAxisRead K true 2 (closedVp K^2 * closedVq K^2 * (closedVq K-1)) = _
  simp only [map_mul, map_pow, map_sub, map_one, hp, hq, mul_assoc, hc]

abbrev OriginalC3ClosedPivotSquareIdeal : Ideal (Polynomial K) :=
  Ideal.span ({(Polynomial.X : Polynomial K)^2} : Set (Polynomial K))

variable [CharZero K]

theorem originalC3ClosedPivotCutRead_mapIdeal :
    Ideal.map (closedVAxisRead K true 2)
      (Ideal.span ({closedVPrincipalEquation 2 (closedVp K) (closedVq K)} : Set (ClosedVPivotPoly K))) =
      OriginalC3ClosedPivotSquareIdeal K := by
  rw [Ideal.map_span, Set.image_singleton, originalC3ClosedPivotCutRead_equation]
  have hu : IsUnit (Polynomial.C (4 : K)) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (4 : K) ≠ 0)).map (Polynomial.C : K →+* Polynomial K)
  exact Ideal.span_singleton_mul_right_unit hu ((Polynomial.X : Polynomial K)^2)

#print axioms originalC3OldPivotCutMark_central
#print axioms originalC3OldPivotCutRead_p
#print axioms originalC3OldPivotCutRead_q
#print axioms originalC3OldPivotCutRead_b
#print axioms originalC3ClosedPivotCutRead_equation
#print axioms originalC3ClosedPivotCutRead_mapIdeal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
