import D5ActualOriginalC3PivotCutEquationRead

/-! Regularity of the exact q₂−2 mark on the old middle V chart,
before the vertex or any arc is imposed. Nonzero is tested using
the same original Cartan-zero coordinate read, and regularity
uses the literal old B[p₂,q₂] chart equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem originalC3OldPivotCutMark_qzero :
    closedVAxisRead K true 0 (closedVAxisMark K true 2) = Polynomial.C (-(2 : K)) := by
  change closedVAxisRead K true 0 (MvPolynomial.X true - MvPolynomial.C (2 : K)) = _
  rw [map_sub, closedVAxisRead_selected, closedVAxisRead_C, ← map_sub, zero_sub]

theorem originalC3OldPivotCutMark_ne_zero :
    originalC3OldPivotCutMark K ≠ 0 := by
  intro h
  have hz := congrArg (closedVPivotSpecialize K (2 : Fin 5)) h
  rw [originalC3OldPivotCutMark_central, map_zero] at hz
  have hc := congrArg (closedVAxisRead K true (0 : K)) hz
  rw [originalC3OldPivotCutMark_qzero, map_zero, Polynomial.C_eq_zero] at hc
  exact (by norm_num : (-(2 : K)) ≠ 0) hc

local instance originalC3OldCutRegularityAlgebra :
    Algebra (OriginalResidualBase K) (EAt K (2 : Fin 5)) := (originalResidualBScalar K 2).toAlgebra

theorem originalC3OldPivotCutMark_mul_left_injective :
    Function.Injective (fun x : EAt K (2 : Fin 5) => originalC3OldPivotCutMark K * x) := by
  let e : EAt K (2 : Fin 5) ≃ₐ[OriginalResidualBase K] OriginalResidualPolynomial K :=
    originalResidualPolynomialEquiv K 2
  have he : e (originalC3OldPivotCutMark K) ≠ 0 := by
    intro h
    exact originalC3OldPivotCutMark_ne_zero K (e.injective (h.trans e.map_zero.symm))
  intro a b h
  apply e.injective
  have hm : e (originalC3OldPivotCutMark K * a) = e (originalC3OldPivotCutMark K * b) :=
    congrArg e h
  rw [e.map_mul, e.map_mul] at hm
  exact mul_left_cancel₀ he hm

#print axioms originalC3OldPivotCutMark_ne_zero
#print axioms originalC3OldPivotCutMark_mul_left_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
