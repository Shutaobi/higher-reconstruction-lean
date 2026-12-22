import D5GeoKMAdjacent45ResidualOverlap
import D5GeoKMA345Direct

/-! The literal A₅→A₄→A₃ ring map on the 345 triple. It goes through
the principal intersection D(p₄q₄)=D(ℓ₄) in the actual fourth pivot.
This is not a comparison to the ambient resolution and inverts no P_v. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

private abbrev a345ThroughQ3 : A345DirectFrom3 c i := a345DirectOpen3 c i (thirdPivotQ c i)
private abbrev a345ThroughL : A345DirectFrom3 c i := a345DirectC3 c i (headFactor c i 3)
private abbrev a345ThroughD : A345DirectFrom3 c i := a345DirectOpen3 c i (a345DirectDen3 c i)
private theorem a345Through_Dread : a345ThroughD c i = a345ThroughQ3 c i * a345ThroughL c i :=
  (a345DirectOpen3 c i).map_mul _ _
private theorem a345Through_Dunit : a345ThroughD c i * a345DirectI3 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := A345DirectFrom3 c i) (a345DirectDen3 c i)
private theorem a345Through_a3Unit : IsUnit (a345DirectOpen3 c i (thirdPivotQ c i)) := by
  refine isUnit_of_mul_eq_one _ (a345ThroughL c i * a345DirectI3 c i) ?_
  change a345ThroughQ3 c i * (a345ThroughL c i * a345DirectI3 c i) = 1
  rw [← mul_assoc, ← a345Through_Dread c i]
  exact a345Through_Dunit c i

def a345ThroughA3 : ThirdNextOpen c i →+* A345DirectFrom3 c i :=
  IsLocalization.Away.lift (S := ThirdNextOpen c i) (g := a345DirectOpen3 c i)
    (thirdPivotQ c i) (a345Through_a3Unit c i)

private theorem a345ThroughA3_C (a : VChart c i) :
    a345ThroughA3 c i (two34Coeff c i a) = a345DirectC3 c i a :=
  IsLocalization.Away.lift_eq (S := ThirdNextOpen c i) (g := a345DirectOpen3 c i)
    (thirdPivotQ c i) (a345Through_a3Unit c i) (thirdPivotScalar c i a)
private theorem a345ThroughA3_Q :
    a345ThroughA3 c i (two34Open c i (thirdPivotQ c i)) = a345ThroughQ3 c i :=
  IsLocalization.Away.lift_eq (S := ThirdNextOpen c i) (g := a345DirectOpen3 c i)
    (thirdPivotQ c i) (a345Through_a3Unit c i) (thirdPivotQ c i)

def a345ThroughA4 : FourthPivot c i →+* A345DirectFrom3 c i :=
  (a345ThroughA3 c i).comp ((adjacent34ReverseHom c i).comp (three34Open c i))

private theorem a345ThroughA4_C (a : VChart c i) :
    a345ThroughA4 c i (fourthPivotScalar c i a) = a345DirectC3 c i a := by
  change a345ThroughA3 c i (adjacent34ReverseHom c i (three34Coeff c i a)) = _
  rw [(actual_adjacent34_scalars c i a).2, a345ThroughA3_C]
private theorem a345ThroughA4_Q :
    a345ThroughA4 c i (fourthPivotQ c i) = a345ThroughD c i := by
  change a345ThroughA3 c i
    (adjacent34ReverseHom c i (three34Open c i (fourthPivotQ c i))) = _
  rw [(actual_adjacent34_coordinates c i).2.2.2, (a345ThroughA3 c i).map_mul,
    a345ThroughA3_C, a345ThroughA3_Q, a345Through_Dread c i]
  exact mul_comm _ _

abbrev a345MiddleDen : FourthPivot c i := fourthPivotP c i * fourthPivotQ c i
abbrev A345MiddleOpen := Localization.Away (a345MiddleDen c i)

theorem actual_a345_middle_den :
    a345MiddleDen c i = fourthPivotScalar c i (headFactor c i 3) := by
  apply sub_eq_zero.mp
  change fourthPivotMk c i (MvPolynomial.X false) * fourthPivotMk c i (MvPolynomial.X true) -
    fourthPivotMk c i (MvPolynomial.C (headFactor c i 3)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def a345MiddleOpenMap : FourthPivot c i →+* A345MiddleOpen c i := algebraMap _ _
private def a345MiddleInv : A345MiddleOpen c i :=
  IsLocalization.Away.invSelf (S := A345MiddleOpen c i) (a345MiddleDen c i)
private theorem a345MiddleUnit :
    a345MiddleOpenMap c i (a345MiddleDen c i) * a345MiddleInv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := A345MiddleOpen c i) (a345MiddleDen c i)
private theorem a345MidFrom4NextUnit : IsUnit (a345MiddleOpenMap c i (fourthPivotQ c i)) := by
  refine isUnit_of_mul_eq_one _
    (a345MiddleOpenMap c i (fourthPivotP c i) * a345MiddleInv c i) ?_
  calc
    _ = a345MiddleOpenMap c i (a345MiddleDen c i) * a345MiddleInv c i := by
      change _ = a345MiddleOpenMap c i (fourthPivotP c i * fourthPivotQ c i) * a345MiddleInv c i
      rw [(a345MiddleOpenMap c i).map_mul]
      ac_rfl
    _ = 1 := a345MiddleUnit c i

/-- The actual A₄[q₄⁻¹] → A₄[(p₄q₄)⁻¹] localization map. -/
def a345MidFrom4Next : FourthNextOpen c i →+* A345MiddleOpen c i :=
  IsLocalization.Away.lift (S := FourthNextOpen c i) (g := a345MiddleOpenMap c i)
    (fourthPivotQ c i) (a345MidFrom4NextUnit c i)
private theorem a345MidFrom4Next_read (a : FourthPivot c i) :
    a345MidFrom4Next c i (a45Open4 c i a) = a345MiddleOpenMap c i a :=
  IsLocalization.Away.lift_eq (S := FourthNextOpen c i) (g := a345MiddleOpenMap c i)
    (fourthPivotQ c i) (a345MidFrom4NextUnit c i) a

private theorem a345MidTo3Unit : IsUnit (a345ThroughA4 c i (a345MiddleDen c i)) := by
  rw [actual_a345_middle_den, a345ThroughA4_C]
  refine isUnit_of_mul_eq_one _ (a345ThroughQ3 c i * a345DirectI3 c i) ?_
  calc
    _ = a345ThroughD c i * a345DirectI3 c i := by
      rw [a345Through_Dread c i]
      change a345ThroughL c i * (a345ThroughQ3 c i * a345DirectI3 c i) = _
      ac_rfl
    _ = 1 := a345Through_Dunit c i

def a345MidTo3 : A345MiddleOpen c i →+* A345DirectFrom3 c i :=
  IsLocalization.Away.lift (S := A345MiddleOpen c i) (g := a345ThroughA4 c i)
    (a345MiddleDen c i) (a345MidTo3Unit c i)
private theorem a345MidTo3_read (a : FourthPivot c i) :
    a345MidTo3 c i (a345MiddleOpenMap c i a) = a345ThroughA4 c i a :=
  IsLocalization.Away.lift_eq (S := A345MiddleOpen c i) (g := a345ThroughA4 c i)
    (a345MiddleDen c i) (a345MidTo3Unit c i) a

abbrev a345Through4Next : FourthNextOpen c i →+* A345DirectFrom3 c i :=
  (a345MidTo3 c i).comp (a345MidFrom4Next c i)
private theorem a345Through4Next_read (a : FourthPivot c i) :
    a345Through4Next c i (a45Open4 c i a) = a345ThroughA4 c i a :=
  (congrArg (a345MidTo3 c i) (a345MidFrom4Next_read c i a)).trans (a345MidTo3_read c i a)
private theorem a345Through4Next_I :
    a345Through4Next c i (a45Inv4 c i) = a345DirectI3 c i := by
  have hu : a45Q4 c i * a45Inv4 c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := FourthNextOpen c i) (fourthPivotQ c i)
  have hq : a345Through4Next c i (a45Q4 c i) = a345ThroughD c i :=
    (a345Through4Next_read c i (fourthPivotQ c i)).trans (a345ThroughA4_Q c i)
  have h := congrArg (a345Through4Next c i) hu
  rw [(a345Through4Next c i).map_mul, hq, (a345Through4Next c i).map_one] at h
  have hj : a345DirectI3 c i * a345ThroughD c i = 1 :=
    (mul_comm _ _).trans (a345Through_Dunit c i)
  calc
    _ = (a345DirectI3 c i * a345ThroughD c i) * a345Through4Next c i (a45Inv4 c i) := by
      rw [hj, one_mul]
    _ = a345DirectI3 c i := by rw [mul_assoc, h, mul_one]

def a345ThroughA5 : FifthPivot c i →+* A345DirectFrom3 c i :=
  (a345Through4Next c i).comp ((adjacent45ReverseHom c i).comp (a45Open5 c i))

private theorem a345ThroughA5_C (a : VChart c i) :
    a345ThroughA5 c i (a345DirectScalar5 c i a) = a345DirectC3 c i a := by
  change a345Through4Next c i (adjacent45ReverseHom c i (a45Coeff5 c i a)) = _
  rw [(actual_adjacent45_scalars c i a).2]
  exact (a345Through4Next_read c i (fourthPivotScalar c i a)).trans (a345ThroughA4_C c i a)
private theorem a345ThroughA5_P :
    a345ThroughA5 c i (fifthPivotP c i) = a345DirectI3 c i := by
  change a345Through4Next c i (adjacent45ReverseHom c i (a45P5 c i)) = _
  rw [(actual_adjacent45_coordinates c i).2.2, a345Through4Next_I]

private theorem a345ThroughA5Unit : IsUnit (a345ThroughA5 c i (a345DirectDen5 c i)) := by
  refine isUnit_of_mul_eq_one _ (a345ThroughQ3 c i) ?_
  rw [a345DirectDen5, (a345ThroughA5 c i).map_mul, a345ThroughA5_P, a345ThroughA5_C]
  calc
    _ = a345ThroughD c i * a345DirectI3 c i := by
      rw [a345Through_Dread c i]
      change (a345DirectI3 c i * a345ThroughL c i) * a345ThroughQ3 c i = _
      ac_rfl
    _ = 1 := a345Through_Dunit c i

def a345ThroughHom : A345DirectFrom5 c i →+* A345DirectFrom3 c i :=
  IsLocalization.Away.lift (S := A345DirectFrom5 c i) (g := a345ThroughA5 c i)
    (a345DirectDen5 c i) (a345ThroughA5Unit c i)

theorem actual_a345_through_reads :
    (∀ a : VChart c i, a345ThroughHom c i (a345DirectOpen5 c i
      (a345DirectScalar5 c i a)) = a345DirectC3 c i a) ∧
    a345ThroughHom c i (a345DirectOpen5 c i (fifthPivotP c i)) = a345DirectI3 c i := by
  constructor
  · intro a
    exact (IsLocalization.Away.lift_eq (S := A345DirectFrom5 c i) (g := a345ThroughA5 c i)
      (a345DirectDen5 c i) (a345ThroughA5Unit c i) (a345DirectScalar5 c i a)).trans
      (a345ThroughA5_C c i a)
  · exact (IsLocalization.Away.lift_eq (S := A345DirectFrom5 c i) (g := a345ThroughA5 c i)
      (a345DirectDen5 c i) (a345ThroughA5Unit c i) (fifthPivotP c i)).trans
      (a345ThroughA5_P c i)

/-- Non-tautological cocycle: the left path is assembled from previously
constructed adjacent maps and middle intersection; the right descends the
separate extreme-coordinate polynomial evaluation and does not use A₄. -/
theorem actual_a345_ratio_cocycle : a345ThroughHom c i = a345DirectHom c i :=
  actual_a345_direct_unique c i (a345ThroughHom c i)
    (actual_a345_through_reads c i).1 (actual_a345_through_reads c i).2

#print axioms actual_a345_middle_den
#print axioms a345MidFrom4Next
#print axioms a345MidTo3
#print axioms a345ThroughHom
#print axioms actual_a345_through_reads
#print axioms actual_a345_ratio_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
