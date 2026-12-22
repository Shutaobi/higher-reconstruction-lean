import D5GeoKMAdjacent45ResidualOverlap
import D5GeoKMA345Direct

/-! The independent A₃→A₄→A₅ hom opposite to a345DirectHom.
The A₄[q₄⁻¹] map is the actual A45 map restricted to the checked A₅ triple,
then p₄ maps to the invertible p₅ℓ₄. Thus the actual A34 arrow can be used.
The round trips use the original generators; no global atlas is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

def a35C5 : VChart c i →+* A345DirectFrom5 c i :=
  (a345DirectOpen5 c i).comp (a345DirectScalar5 c i)
def a35P5 : A345DirectFrom5 c i := a345DirectOpen5 c i (fifthPivotP c i)
def a35I5 : A345DirectFrom5 c i :=
  IsLocalization.Away.invSelf (S := A345DirectFrom5 c i) (a345DirectDen5 c i)

private abbrev a35D5 : A345DirectFrom5 c i := a345DirectOpen5 c i (a345DirectDen5 c i)
private abbrev a35D3 : A345DirectFrom3 c i := a345DirectOpen3 c i (a345DirectDen3 c i)
private abbrev a35Q3 : A345DirectFrom3 c i := a345DirectOpen3 c i (thirdPivotQ c i)
private abbrev a35P3 : A345DirectFrom3 c i := a345DirectOpen3 c i (thirdPivotP c i)
private abbrev a35L5 : A345DirectFrom5 c i := a35C5 c i (headFactor c i 3)
private abbrev a35L3 : A345DirectFrom3 c i := a345DirectC3 c i (headFactor c i 3)

private theorem a35_D5_read : a35D5 c i = a35P5 c i * a35L5 c i :=
  (a345DirectOpen5 c i).map_mul _ _
private theorem a35_D3_read : a35D3 c i = a35Q3 c i * a35L3 c i :=
  (a345DirectOpen3 c i).map_mul _ _
private theorem a35_D5_unit : a35D5 c i * a35I5 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := A345DirectFrom5 c i) (a345DirectDen5 c i)
private theorem a35_D3_unit : a35D3 c i * a345DirectI3 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := A345DirectFrom3 c i) (a345DirectDen3 c i)
private theorem a35_D3_extra_unit : (a345DirectI3 c i * a35L3 c i) * a35Q3 c i = 1 := by
  calc
    _ = a35D3 c i * a345DirectI3 c i := by rw [a35_D3_read]; ac_rfl
    _ = 1 := a35_D3_unit c i
private theorem a35_D5_extra_unit : (a35I5 c i * a35L5 c i) * a35P5 c i = 1 := by
  calc
    _ = a35D5 c i * a35I5 c i := by rw [a35_D5_read]; ac_rfl
    _ = 1 := a35_D5_unit c i

private theorem a35_inverse_unique {B : Type u} [CommRing B]
    (p x y : B) (hx : p * x = 1) (hy : p * y = 1) : x = y := by
  calc
    x = x * (p * y) := by rw [hy, mul_one]
    _ = (p * x) * y := by ac_rfl
    _ = y := by rw [hx, one_mul]

private theorem a35_fifthPrevious_unit : IsUnit (a345DirectOpen5 c i (fifthPivotP c i)) := by
  refine isUnit_of_mul_eq_one _ (a35L5 c i * a35I5 c i) ?_
  change a35P5 c i * (a35L5 c i * a35I5 c i) = 1
  rw [← mul_assoc, ← a35_D5_read c i]
  exact a35_D5_unit c i

private def a35FromFifthPrevious : FifthPreviousOpen c i →+* A345DirectFrom5 c i :=
  IsLocalization.Away.lift (S := FifthPreviousOpen c i) (g := a345DirectOpen5 c i)
    (fifthPivotP c i) (a35_fifthPrevious_unit c i)
private theorem a35FromFifthPrevious_C (a : VChart c i) :
    a35FromFifthPrevious c i (a45Coeff5 c i a) = a35C5 c i a :=
  IsLocalization.Away.lift_eq (S := FifthPreviousOpen c i) (g := a345DirectOpen5 c i)
    (fifthPivotP c i) (a35_fifthPrevious_unit c i) (a345DirectScalar5 c i a)
private theorem a35FromFifthPrevious_P : a35FromFifthPrevious c i (a45P5 c i) = a35P5 c i :=
  IsLocalization.Away.lift_eq (S := FifthPreviousOpen c i) (g := a345DirectOpen5 c i)
    (fifthPivotP c i) (a35_fifthPrevious_unit c i) (fifthPivotP c i)

private def a35FromFourth : FourthPivot c i →+* A345DirectFrom5 c i :=
  (a35FromFifthPrevious c i).comp ((adjacent45ForwardHom c i).comp (a45Open4 c i))
private theorem a35FromFourth_C (a : VChart c i) :
    a35FromFourth c i (fourthPivotScalar c i a) = a35C5 c i a := by
  have h : adjacent45ForwardHom c i (a45Coeff4 c i a) = a45Coeff5 c i a :=
    (actual_adjacent45_scalars c i a).1
  change a35FromFifthPrevious c i (adjacent45ForwardHom c i (a45Coeff4 c i a)) = _
  rw [h, a35FromFifthPrevious_C]
private theorem a35FromFourth_P : a35FromFourth c i (fourthPivotP c i) = a35D5 c i := by
  have h : adjacent45ForwardHom c i (a45P4 c i) =
      a45Coeff5 c i (headFactor c i 3) * a45P5 c i :=
    (actual_adjacent45_coordinates c i).1
  change a35FromFifthPrevious c i (adjacent45ForwardHom c i (a45P4 c i)) = _
  rw [h, (a35FromFifthPrevious c i).map_mul, a35FromFifthPrevious_C,
    a35FromFifthPrevious_P, a35_D5_read c i]
  exact mul_comm _ _
private theorem a35_fromFourth_unit : IsUnit (a35FromFourth c i (fourthPivotP c i)) := by
  rw [a35FromFourth_P]
  exact isUnit_of_mul_eq_one _ _ (a35_D5_unit c i)
private def a35FromFourthPrevious : FourthPreviousOpen c i →+* A345DirectFrom5 c i :=
  IsLocalization.Away.lift (S := FourthPreviousOpen c i) (g := a35FromFourth c i)
    (fourthPivotP c i) (a35_fromFourth_unit c i)
private theorem a35FromFourthPrevious_read (a : FourthPivot c i) :
    a35FromFourthPrevious c i (three34Open c i a) = a35FromFourth c i a :=
  IsLocalization.Away.lift_eq (S := FourthPreviousOpen c i) (g := a35FromFourth c i)
    (fourthPivotP c i) (a35_fromFourth_unit c i) a
private theorem a35FromFourthPrevious_C (a : VChart c i) :
    a35FromFourthPrevious c i (three34Coeff c i a) = a35C5 c i a :=
  (a35FromFourthPrevious_read c i (fourthPivotScalar c i a)).trans (a35FromFourth_C c i a)
private theorem a35FromFourthPrevious_P :
    a35FromFourthPrevious c i (three34Open c i (fourthPivotP c i)) = a35D5 c i :=
  (a35FromFourthPrevious_read c i (fourthPivotP c i)).trans (a35FromFourth_P c i)
private theorem a35FromFourthPrevious_I :
    a35FromFourthPrevious c i (three34Inv c i) = a35I5 c i := by
  have h : three34Open c i (fourthPivotP c i) * three34Inv c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := FourthPreviousOpen c i) (fourthPivotP c i)
  have h' := congrArg (a35FromFourthPrevious c i) h
  rw [(a35FromFourthPrevious c i).map_mul, a35FromFourthPrevious_P,
    (a35FromFourthPrevious c i).map_one] at h'
  exact a35_inverse_unique _ _ _ h' (a35_D5_unit c i)

private def a35FromThird : ThirdPivot c i →+* A345DirectFrom5 c i :=
  (a35FromFourthPrevious c i).comp ((adjacent34ForwardHom c i).comp (two34Open c i))
private theorem a35FromThird_C (a : VChart c i) :
    a35FromThird c i (thirdPivotScalar c i a) = a35C5 c i a := by
  have h : adjacent34ForwardHom c i (two34Coeff c i a) = three34Coeff c i a :=
    (actual_adjacent34_scalars c i a).1
  change a35FromFourthPrevious c i (adjacent34ForwardHom c i (two34Coeff c i a)) = _
  rw [h, a35FromFourthPrevious_C]
private theorem a35FromThird_P :
    a35FromThird c i (thirdPivotP c i) = a35C5 c i (headFactor c i 2) * a35D5 c i := by
  have h : adjacent34ForwardHom c i (two34Open c i (thirdPivotP c i)) =
      three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i) :=
    (actual_adjacent34_coordinates c i).1
  change a35FromFourthPrevious c i (adjacent34ForwardHom c i (two34Open c i (thirdPivotP c i))) = _
  rw [h, (a35FromFourthPrevious c i).map_mul, a35FromFourthPrevious_C, a35FromFourthPrevious_P]
private theorem a35FromThird_Q :
    a35FromThird c i (thirdPivotQ c i) = a35I5 c i := by
  have h : adjacent34ForwardHom c i (two34Open c i (thirdPivotQ c i)) =
      three34Inv c i := (actual_adjacent34_coordinates c i).2.1
  change a35FromFourthPrevious c i (adjacent34ForwardHom c i (two34Open c i (thirdPivotQ c i))) = _
  rw [h, a35FromFourthPrevious_I]
private theorem a35_fromThird_unit : IsUnit (a35FromThird c i (a345DirectDen3 c i)) := by
  refine isUnit_of_mul_eq_one _ (a35P5 c i) ?_
  change a35FromThird c i (thirdPivotQ c i * thirdPivotScalar c i (headFactor c i 3)) * a35P5 c i = 1
  rw [(a35FromThird c i).map_mul, a35FromThird_Q, a35FromThird_C]
  exact a35_D5_extra_unit c i

/-- The reverse A₃→A₅ ring hom on the original extreme triple denominators,
assembled from the checked directions of both adjacent comparisons. -/
def a35ReverseHom : A345DirectFrom3 c i →+* A345DirectFrom5 c i :=
  IsLocalization.Away.lift (S := A345DirectFrom3 c i) (g := a35FromThird c i)
    (a345DirectDen3 c i) (a35_fromThird_unit c i)

private theorem a35Reverse_read (a : ThirdPivot c i) :
    a35ReverseHom c i (a345DirectOpen3 c i a) = a35FromThird c i a :=
  IsLocalization.Away.lift_eq (S := A345DirectFrom3 c i) (g := a35FromThird c i)
    (a345DirectDen3 c i) (a35_fromThird_unit c i) a
private theorem a35Reverse_C (a : VChart c i) :
    a35ReverseHom c i (a345DirectC3 c i a) = a35C5 c i a :=
  (a35Reverse_read c i (thirdPivotScalar c i a)).trans (a35FromThird_C c i a)
private theorem a35Reverse_P :
    a35ReverseHom c i (a35P3 c i) = a35C5 c i (headFactor c i 2) * a35D5 c i :=
  (a35Reverse_read c i (thirdPivotP c i)).trans (a35FromThird_P c i)
private theorem a35Reverse_Q : a35ReverseHom c i (a35Q3 c i) = a35I5 c i :=
  (a35Reverse_read c i (thirdPivotQ c i)).trans (a35FromThird_Q c i)
private theorem a35Reverse_D :
    a35ReverseHom c i (a35D3 c i) = a35I5 c i * a35L5 c i := by
  rw [a35_D3_read c i, (a35ReverseHom c i).map_mul, a35Reverse_Q, a35Reverse_C]
private theorem a35Reverse_I :
    a35ReverseHom c i (a345DirectI3 c i) = a35P5 c i := by
  have hh := congrArg (a35ReverseHom c i) (a35_D3_unit c i)
  rw [(a35ReverseHom c i).map_mul, a35Reverse_D, (a35ReverseHom c i).map_one] at hh
  exact a35_inverse_unique _ _ _ hh (a35_D5_extra_unit c i)

private theorem a35Direct_D :
    a345DirectHom c i (a35D5 c i) = a345DirectI3 c i * a35L3 c i := by
  rw [a35_D5_read c i, (a345DirectHom c i).map_mul]
  exact congrArg₂ (· * ·) (actual_a345_direct_reads c i).2
    ((actual_a345_direct_reads c i).1 (headFactor c i 3))
private theorem a35Direct_I : a345DirectHom c i (a35I5 c i) = a35Q3 c i := by
  have hh := congrArg (a345DirectHom c i) (a35_D5_unit c i)
  rw [(a345DirectHom c i).map_mul, a35Direct_D, (a345DirectHom c i).map_one] at hh
  exact a35_inverse_unique _ _ _ hh (a35_D3_extra_unit c i)
private theorem a35ThirdProduct :
    a35P3 c i * a35Q3 c i = a345DirectC3 c i (headFactor c i 2) := by
  have h : thirdPivotP c i * thirdPivotQ c i = thirdPivotScalar c i (headFactor c i 2) := by
    apply sub_eq_zero.mp
    change thirdPivotMk c i (MvPolynomial.X false) * thirdPivotMk c i (MvPolynomial.X true) -
      thirdPivotMk c i (MvPolynomial.C (headFactor c i 2)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [(a345DirectOpen3 c i).map_mul] using congrArg (a345DirectOpen3 c i) h

theorem actual_a35_direct_after_reverse :
    (a345DirectHom c i).comp (a35ReverseHom c i) = RingHom.id (A345DirectFrom3 c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a345DirectDen3 c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change a345DirectHom c i (a35ReverseHom c i (a345DirectC3 c i a)) = a345DirectC3 c i a
    rw [a35Reverse_C]
    exact (actual_a345_direct_reads c i).1 a
  · intro j
    cases j
    · change a345DirectHom c i (a35ReverseHom c i (a35P3 c i)) = a35P3 c i
      have hc : a345DirectHom c i (a35C5 c i (headFactor c i 2)) =
          a345DirectC3 c i (headFactor c i 2) :=
        (actual_a345_direct_reads c i).1 (headFactor c i 2)
      rw [a35Reverse_P, (a345DirectHom c i).map_mul, hc, a35Direct_D]
      calc
        _ = a35P3 c i * (a35D3 c i * a345DirectI3 c i) := by
          rw [← a35ThirdProduct c i, a35_D3_read c i]
          ac_rfl
        _ = _ := by rw [a35_D3_unit, mul_one]
    · change a345DirectHom c i (a35ReverseHom c i (a35Q3 c i)) = a35Q3 c i
      rw [a35Reverse_Q, a35Direct_I]

theorem actual_a35_reverse_after_direct :
    (a35ReverseHom c i).comp (a345DirectHom c i) = RingHom.id (A345DirectFrom5 c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a345DirectDen5 c i))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change a35ReverseHom c i (a345DirectHom c i (a35C5 c i a)) = a35C5 c i a
    exact (congrArg (a35ReverseHom c i) ((actual_a345_direct_reads c i).1 a)).trans (a35Reverse_C c i a)
  · change a35ReverseHom c i (a345DirectHom c i (a35P5 c i)) = a35P5 c i
    exact (congrArg (a35ReverseHom c i) (actual_a345_direct_reads c i).2).trans (a35Reverse_I c i)

/-- The actual extreme-chart overlap ring equivalence, with both compositions. -/
def actual_a35_overlap : A345DirectFrom3 c i ≃+* A345DirectFrom5 c i :=
  RingEquiv.ofRingHom (a35ReverseHom c i) (a345DirectHom c i)
    (actual_a35_reverse_after_direct c i) (actual_a35_direct_after_reverse c i)

theorem actual_a35_overlap_coordinates :
    (∀ a : VChart c i, actual_a35_overlap c i (a345DirectC3 c i a) = a35C5 c i a) ∧
    actual_a35_overlap c i (a345DirectOpen3 c i (thirdPivotP c i)) =
      a35C5 c i (headFactor c i 2) * a345DirectOpen5 c i (a345DirectDen5 c i) ∧
    actual_a35_overlap c i (a345DirectOpen3 c i (thirdPivotQ c i)) = a35I5 c i ∧
    (actual_a35_overlap c i).symm (a35P5 c i) = a345DirectI3 c i :=
  ⟨a35Reverse_C c i, a35Reverse_P c i, a35Reverse_Q c i, (actual_a345_direct_reads c i).2⟩

#print axioms a35ReverseHom
#print axioms actual_a35_direct_after_reverse
#print axioms actual_a35_reverse_after_direct
#print axioms actual_a35_overlap
#print axioms actual_a35_overlap_coordinates

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
