import HROriginalKMClosedVWireReads
import HROriginalKMClosedVSpecializationKernel
import HROriginalKMClosedVPolynomial
import HROriginalKMClosedFibreActualChartQuotient

/-! The equations of the genuine V-side closed fibre (the closed point
in the completed target, not t=0 in the surface) under the exact old
ordered pivot polynomial identification. No radical is taken. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open UniversalResidual HROriginalSecondChartOriginalSurface
open HROriginalKMClosedWireOrigin HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] (r : Fin 5)

theorem closedVRootIdeal_le_original :
    closedVPivotRootIdeal K r ≤ originalClosedChartFibreIdeal (originalPivotSurfaceScalar K r) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  rw [← closedVWire_root_beforeSpecialize K r j]
  have hj : originalWireOriginMark K (.inr (some j)) ∈ originalWireOriginIdeal K :=
    Ideal.subset_span (Set.mem_range_self (Sum.inr (some j) : Sum Bool (Option (Fin 5))))
  exact Ideal.mem_map_of_mem _ hj

private theorem closedVWire_mark_in_ideal (a : Sum Bool (Option (Fin 5))) :
    closedVWireRead K r (originalWireOriginMark K a) ∈
      closedVDoubleEquationIdeal r (closedVp K) (closedVq K) := by
  let I := closedVDoubleEquationIdeal r (closedVp K) (closedVq K)
  have hZ : closedVWireRead K r (originalWireOriginMark K (.inr none)) ∈ I := by
    rw [closedVWireRead_Z]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have htail : closedVp K * closedVv K ^ r.val - closedVv K ^ 3 ∈ I := by
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hY : closedVWireRead K r (originalWireOriginMark K (.inl true)) ∈ I := by
    rw [closedVWireRead_Y]
    exact I.sub_mem (I.neg_mem (I.mul_mem_left _ htail)) (I.mul_mem_left _ hZ)
  cases a with
  | inl j =>
    cases j
    · rw [closedVWireRead_X]
      have hz₂ : closedVWireRead K r (originalWireOriginMark K (.inr none)) ^ 2 ∈ I := by
        rw [pow_two]
        exact I.mul_mem_left _ hZ
      exact I.add_mem (I.mul_mem_left _ hY) hz₂
    · exact hY
  | inr j =>
    cases j with
    | none => exact hZ
    | some j => rw [closedVWireRead_root]; exact I.zero_mem

variable [CharZero K]

theorem closedVImage_eq_twoEquations :
    Ideal.map (closedVPivotSpecialize K r) (originalClosedChartFibreIdeal (originalPivotSurfaceScalar K r)) =
      closedVDoubleEquationIdeal r (closedVp K) (closedVq K) := by
  change Ideal.map (closedVPivotSpecialize K r) (Ideal.map (originalPivotSurfaceScalar K r)
    (originalWireOriginIdeal K)) = _
  rw [Ideal.map_map]
  change Ideal.map (closedVWireRead K r) (Ideal.span (Set.range (originalWireOriginMark K))) = _
  rw [Ideal.map_span]
  let I := Ideal.span (closedVWireRead K r '' Set.range (originalWireOriginMark K))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨a,rfl⟩, rfl⟩
    exact closedVWire_mark_in_ideal K r a
  · have hmem (a : Sum Bool (Option (Fin 5))) : closedVWireRead K r (originalWireOriginMark K a) ∈ I :=
      Ideal.subset_span ⟨_, Set.mem_range_self a, rfl⟩
    have hZ : closedVq K * closedVv K ^ (4-r.val) - closedVv K ^ 2 ∈ I := by
      rw [← closedVWireRead_Z]
      exact hmem (.inr none)
    let b : ClosedVPivotPoly K := closedVp K * closedVv K ^ r.val - closedVv K ^ 3
    have hY : -(2 * b) - 2 * closedVv K * closedVWireRead K r (originalWireOriginMark K (.inr none)) ∈ I := by
      rw [← closedVWireRead_Y]
      exact hmem (.inl true)
    have hmul : (-(2 : ClosedVPivotPoly K)) * b ∈ I := by
      rw [neg_mul]
      rw [← sub_add_cancel (-(2 * b))
        (2 * closedVv K * closedVWireRead K r (originalWireOriginMark K (.inr none)))]
      exact I.add_mem hY (I.mul_mem_left _ (hmem (.inr none)))
    have hi : MvPolynomial.C ((-(2 : K))⁻¹) * (-(2 : ClosedVPivotPoly K)) = 1 := by
      have h2 : (-(2 : ClosedVPivotPoly K)) = MvPolynomial.C (-(2 : K)) := by
        rw [map_neg, map_ofNat]
      rw [h2, ← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr two_ne_zero), map_one]
    have hb := I.mul_mem_left (MvPolynomial.C ((-(2 : K))⁻¹)) hmul
    rw [← mul_assoc, hi, one_mul] at hb
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact hZ
    · rw [Set.mem_singleton_iff.mp h]
      exact hb

theorem closedVImage_eq_principal :
    Ideal.map (closedVPivotSpecialize K r) (originalClosedChartFibreIdeal (originalPivotSurfaceScalar K r)) =
      Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)} :=
  (closedVImage_eq_twoEquations K r).trans (closedVDoubleEquationIdeal_eq_principal r _ _)

#print axioms closedVRootIdeal_le_original
#print axioms closedVImage_eq_twoEquations
#print axioms closedVImage_eq_principal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
