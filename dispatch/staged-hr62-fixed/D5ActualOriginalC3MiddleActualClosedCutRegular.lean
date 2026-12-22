import D5ActualOriginalC3PivotCutEquationRead

/-! The literal q₂−2 cut remains regular on the *nonreduced* middle
chart of the original vertex fibre. Its equation maps to 4p₂² in
the domain of the cut line, so any equation w a = g b forces
b to be divisible by w. This is the Cartier base-change check
needed for the restriction of the actual boundary class. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev originalC3FibreEq : ClosedVPivotPoly K :=
  closedVPrincipalEquation 2 (closedVp K) (closedVq K)

private theorem originalC3ClosedCut_polynomial_ne_zero :
    closedVAxisMark K true 2 ≠ 0 := by
  intro h
  have hz := congrArg (closedVAxisRead K true (0 : K)) h
  change closedVAxisRead K true 0 (MvPolynomial.X true - MvPolynomial.C (2 : K)) =
    closedVAxisRead K true 0 0 at hz
  rw [map_sub, closedVAxisRead_selected, closedVAxisRead_C, map_zero, ← map_sub,
    zero_sub, Polynomial.C_eq_zero] at hz
  exact (by norm_num : (-(2 : K)) ≠ 0) hz

private theorem originalC3ClosedCut_mem_of_mul (a : ClosedVPivotPoly K)
    (ha : closedVAxisMark K true 2 * a ∈ Ideal.span {originalC3FibreEq K}) :
    a ∈ Ideal.span {originalC3FibreEq K} := by
  let w := closedVAxisMark K true (2 : K)
  let g := originalC3FibreEq K
  let f := closedVAxisRead K true (2 : K)
  have hw : f w = 0 := by
    change closedVAxisRead K true 2 (MvPolynomial.X true - MvPolynomial.C (2 : K)) = 0
    rw [map_sub, closedVAxisRead_selected, closedVAxisRead_C, sub_self]
  have hg : f g ≠ 0 := by
    change closedVAxisRead K true 2 (closedVPrincipalEquation 2 (closedVp K) (closedVq K)) ≠ 0
    rw [originalC3ClosedPivotCutRead_equation]
    exact mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (by
      rw [Polynomial.C_eq_zero]
      norm_num)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
  have he : f w * f a = f g * f b := by
    simpa only [map_mul] using congrArg f hb
  rw [hw, zero_mul] at he
  have hb₀ : f b = 0 := (mul_eq_zero.mp he.symm).resolve_left hg
  have hbmem : b ∈ Ideal.span {w} := by
    change b ∈ closedVAxisIdeal K true 2
    rw [← closedVAxisRead_ker]
    exact RingHom.mem_ker.mpr hb₀
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hbmem
  apply Ideal.mem_span_singleton.mpr
  refine ⟨c, mul_left_cancel₀ (originalC3ClosedCut_polynomial_ne_zero K) ?_⟩
  calc
    w * a = g * b := hb
    _ = w * (g * c) := by rw [hc]; ac_rfl

theorem originalC3MiddleClosedHypersurface_cut_regular :
    Function.Injective (fun x : ClosedVHypersurface K 2 =>
      closedVHypersurfaceRead K 2 (closedVAxisMark K true 2) * x) := by
  let I : Ideal (ClosedVPivotPoly K) := Ideal.span {originalC3FibreEq K}
  let m : ClosedVPivotPoly K →+* ClosedVHypersurface K 2 := Ideal.Quotient.mk I
  let w := closedVAxisMark K true (2 : K)
  have hs : Function.Surjective m := Ideal.Quotient.mk_surjective
  intro x y h
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  change m w * m a = m w * m b at h
  have hz : m (w * (a - b)) = 0 := by rw [mul_sub, map_sub, map_mul, map_mul, h, sub_self]
  apply sub_eq_zero.mp
  change m a - m b = 0
  rw [← m.map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (originalC3ClosedCut_mem_of_mul K (a - b) (Ideal.Quotient.eq_zero_iff_mem.mp hz))

variable (c i : K) (hi : i ^ 2 = -1)

local instance originalC3MiddleClosedRegularityRing : CommRing (ClosedVField K c i hi 2) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K (2 : Fin 5)) i hi (residue c)

theorem originalC3MiddleActualClosedFibre_cut_regular :
    Function.Injective (fun x : ClosedVField K c i hi 2 =>
      closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2) * x) := by
  let e : ClosedVField K c i hi 2 ≃+* ClosedVHypersurface K 2 := closedVActualFibreEquiv K c i hi 2
  let w := closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)
  have hw : e w = closedVHypersurfaceRead K 2 (closedVAxisMark K true 2) :=
    closedVActualPolynomialRead_equiv K c i hi 2 (closedVAxisMark K true 2)
  intro x y h
  apply e.injective
  have hm : e (w * x) = e (w * y) := congrArg e h
  rw [e.map_mul, e.map_mul, hw] at hm
  exact originalC3MiddleClosedHypersurface_cut_regular K hm

#print axioms originalC3MiddleClosedHypersurface_cut_regular
#print axioms originalC3MiddleActualClosedFibre_cut_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
