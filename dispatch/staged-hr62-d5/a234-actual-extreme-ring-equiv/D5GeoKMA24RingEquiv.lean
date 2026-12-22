import D5GeoKMA234Back

/-! Both inverse identities on the literal A₂/A₄ extreme ratio rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

local instance a24EquivSecondRing : CommRing (Adjacent c i) :=
  Ideal.Quotient.commRing (adjacentIdeal c i)
local instance a24EquivSecondModule : Module (Adjacent c i) (Adjacent c i) :=
  @Semiring.toModule (Adjacent c i) (Ideal.Quotient.semiring (adjacentIdeal c i))
local instance a24EquivSecondAction : DistribMulAction (Adjacent c i) (Adjacent c i) :=
  (a24EquivSecondModule c i).toDistribMulAction
local instance a24EquivFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a24EquivFourthModule : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a24EquivFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a24EquivFourthModule c i).toDistribMulAction

private abbrev a24P2 := a234DirectOpen2 c i (adjacentP c i)
private abbrev a24Q2 := a234DirectOpen2 c i (adjacentQ c i)
private abbrev a24L2 := a234DirectC2 c i (headFactor c i 2)
private abbrev a24D2 := a234DirectOpen2 c i (a234DirectDen2 c i)
private abbrev a24P4 := a234DirectOpen4 c i (fourthPivotP c i)
private abbrev a24Q4 := a234DirectOpen4 c i (fourthPivotQ c i)
private abbrev a24L4 := a234BackC4 c i (headFactor c i 2)
private abbrev a24D4 := a234DirectOpen4 c i (a234DirectDen4 c i)

private theorem a24_inv_unique {R : Type u} [CommMonoid R] (d a b : R)
    (ha : d * a = 1) (hb : d * b = 1) : a = b := by
  calc
    a = (d * b) * a := by rw [hb, one_mul]
    _ = b * (d * a) := by ac_rfl
    _ = b := by rw [ha, mul_one]

private theorem a24D2_read : a24D2 c i = a24Q2 c i * a24L2 c i :=
  (a234DirectOpen2 c i).map_mul _ _

private theorem a24D4_read : a24D4 c i = a24P4 c i * a24L4 c i :=
  (a234DirectOpen4 c i).map_mul _ _

private theorem a24F_C (a : VChart c i) :
    a234DirectHom c i (a234BackC4 c i a) = a234DirectC2 c i a :=
  (actual_a234_direct_reads c i (fourthPivotScalar c i a)).trans (a234DirectQuot_C c i a)
private theorem a24F_P : a234DirectHom c i (a24P4 c i) = a234DirectI2 c i :=
  (actual_a234_direct_reads c i (fourthPivotP c i)).trans (a234DirectQuot_P c i)
private theorem a24F_Q : a234DirectHom c i (a24Q4 c i) = a234DirectQ4Value c i :=
  (actual_a234_direct_reads c i (fourthPivotQ c i)).trans (a234DirectQuot_Q c i)
private theorem a24B_C (a : VChart c i) :
    a234BackHom c i (a234DirectC2 c i a) = a234BackC4 c i a :=
  (actual_a234_back_reads c i (adjacentScalar c i a)).trans (a234BackQuot_C c i a)
private theorem a24B_P : a234BackHom c i (a24P2 c i) = a234BackP2Value c i :=
  (actual_a234_back_reads c i (adjacentP c i)).trans (a234BackQuot_P c i)
private theorem a24B_Q : a234BackHom c i (a24Q2 c i) = a234BackI4 c i :=
  (actual_a234_back_reads c i (adjacentQ c i)).trans (a234BackQuot_Q c i)

private theorem a24F_D : a234DirectHom c i (a24D4 c i) = a234DirectI2 c i * a24L2 c i := by
  rw [a24D4_read, (a234DirectHom c i).map_mul, a24F_P, a24F_C]
private theorem a24B_D : a234BackHom c i (a24D2 c i) = a234BackI4 c i * a24L4 c i := by
  rw [a24D2_read, (a234BackHom c i).map_mul, a24B_Q, a24B_C]

private theorem a24F_I : a234DirectHom c i (a234BackI4 c i) = a24Q2 c i := by
  have h := congrArg (a234DirectHom c i) (a234BackUnit4 c i)
  rw [(a234DirectHom c i).map_mul, a24F_D, (a234DirectHom c i).map_one] at h
  apply a24_inv_unique _ _ _ h
  calc
    _ = a24D2 c i * a234DirectI2 c i := by rw [a24D2_read]; ac_rfl
    _ = 1 := a234DirectUnit2 c i
private theorem a24B_I : a234BackHom c i (a234DirectI2 c i) = a24P4 c i := by
  have h := congrArg (a234BackHom c i) (a234DirectUnit2 c i)
  rw [(a234BackHom c i).map_mul, a24B_D, (a234BackHom c i).map_one] at h
  apply a24_inv_unique _ _ _ h
  calc
    _ = a24D4 c i * a234BackI4 c i := by rw [a24D4_read]; ac_rfl
    _ = 1 := a234BackUnit4 c i

private theorem a24Local_pq2 :
    a24P2 c i * a24Q2 c i = a234DirectC2 c i (headFactor c i 1) := by
  have h : adjacentP c i * adjacentQ c i = adjacentScalar c i (headFactor c i 1) := by
    apply sub_eq_zero.mp
    change adjacentMk c i (MvPolynomial.X false) * adjacentMk c i (MvPolynomial.X true) -
      adjacentMk c i (MvPolynomial.C (headFactor c i 1)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [(a234DirectOpen2 c i).map_mul] using congrArg (a234DirectOpen2 c i) h

private theorem a24Local_pq4 :
    a24P4 c i * a24Q4 c i = a234BackC4 c i (headFactor c i 3) := by
  have h : fourthPivotP c i * fourthPivotQ c i = fourthPivotScalar c i (headFactor c i 3) := by
    apply sub_eq_zero.mp
    change fourthPivotMk c i (MvPolynomial.X false) * fourthPivotMk c i (MvPolynomial.X true) -
      fourthPivotMk c i (MvPolynomial.C (headFactor c i 3)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [(a234DirectOpen4 c i).map_mul] using congrArg (a234DirectOpen4 c i) h

theorem actual_a24_direct_after_back :
    (a234DirectHom c i).comp (a234BackHom c i) = RingHom.id (A234DirectFrom2 c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a234DirectDen2 c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change a234DirectHom c i (a234BackHom c i (a234DirectC2 c i a)) = a234DirectC2 c i a
    rw [a24B_C, a24F_C]
  · intro j
    cases j
    · change a234DirectHom c i (a234BackHom c i (a24P2 c i)) = a24P2 c i
      rw [a24B_P, a234BackP2Value, (a234DirectHom c i).map_mul, a24F_D, a24F_C]
      calc
        _ = a24P2 c i * (a24D2 c i * a234DirectI2 c i) := by
          rw [← a24Local_pq2, a24D2_read]
          ac_rfl
        _ = _ := by rw [a234DirectUnit2, mul_one]
    · change a234DirectHom c i (a234BackHom c i (a24Q2 c i)) = a24Q2 c i
      rw [a24B_Q, a24F_I]

theorem actual_a24_back_after_direct :
    (a234BackHom c i).comp (a234DirectHom c i) = RingHom.id (A234DirectFrom4 c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a234DirectDen4 c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change a234BackHom c i (a234DirectHom c i (a234BackC4 c i a)) = a234BackC4 c i a
    rw [a24F_C, a24B_C]
  · intro j
    cases j
    · change a234BackHom c i (a234DirectHom c i (a24P4 c i)) = a24P4 c i
      rw [a24F_P, a24B_I]
    · change a234BackHom c i (a234DirectHom c i (a24Q4 c i)) = a24Q4 c i
      rw [a24F_Q, a234DirectQ4Value, (a234BackHom c i).map_mul, a24B_D, a24B_C]
      calc
        _ = a24Q4 c i * (a24D4 c i * a234BackI4 c i) := by
          rw [← a24Local_pq4, a24D4_read]
          ac_rfl
        _ = _ := by rw [a234BackUnit4, mul_one]

/-- The original extreme A₂/A₄ chart change, in both directions. -/
def actual_a24_overlap : A234DirectFrom2 c i ≃+* A234DirectFrom4 c i :=
  RingEquiv.ofRingHom (a234BackHom c i) (a234DirectHom c i)
    (actual_a24_back_after_direct c i) (actual_a24_direct_after_back c i)

#print axioms actual_a24_direct_after_back
#print axioms actual_a24_back_after_direct
#print axioms actual_a24_overlap

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
