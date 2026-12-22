import HigherReconstruction.DiagonalBRTVPointKoszulActualRowComparison31

/-! The reduced pure operators on the actual exterior coordinates.
Contraction reads only the slot above the output; insertion reads only
the slot below it. These slot rules arise from the original basis,
before making any Tate cycle-elimination claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators CompletedDiagonalSpecialization
open DiagonalOrdinary DiagonalExterior DiagonalWeights DiagonalRect DiagonalMixed ExteriorFiniteBasis
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (b : I → P k I)

def pointExteriorMask31 (l : ℤ) (z : Leg I → R) (i : Leg I) : R :=
  if len I i=l then z i else 0

def PointExteriorSupport31 (l : ℤ) (z : Leg I → R) : Prop :=
  ∀ i, len I i≠l → z i=0

theorem pointExteriorMask31_support (l : ℤ) (z : Leg I → R) :
    PointExteriorSupport31 l (pointExteriorMask31 l z) :=
  fun _ h => if_neg h

theorem pointExteriorMask31_zero_of (l : ℤ) (z : Leg I → R)
    (h : ∀ i, len I i=l → z i=0) : pointExteriorMask31 l z = 0 := by
  funext i
  by_cases hi : len I i=l
  · rw [pointExteriorMask31, if_pos hi, h i hi]
    rfl
  · exact if_neg hi

theorem pointExteriorMask31_fixed (l : ℤ) (z : Leg I → R)
    (h : PointExteriorSupport31 l z) : pointExteriorMask31 l z = z := by
  funext i
  by_cases hi : len I i=l
  · exact if_pos hi
  · rw [pointExteriorMask31, if_neg hi, h i hi]

abbrev pointExteriorC31 := pointKoszulReducedMatrix31 s (pointAmbientContract31 k I)
abbrev pointExteriorA31 := pointKoszulReducedMatrix31 s (wedge b)

theorem pointExteriorC31_zero : pointExteriorC31 s (0 : Leg I → R) = 0 := by
  funext i
  simp [pointExteriorC31, pointKoszulReducedMatrix31]

theorem pointExteriorA31_zero : pointExteriorA31 s b (0 : Leg I → R) = 0 := by
  funext i
  simp [pointExteriorA31, pointKoszulReducedMatrix31]

theorem pointExteriorC31_add (v w : Leg I → R) :
    pointExteriorC31 s (v+w) = pointExteriorC31 s v + pointExteriorC31 s w := by
  funext i
  simp only [pointExteriorC31, pointKoszulReducedMatrix31, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pointExteriorA31_add (v w : Leg I → R) :
    pointExteriorA31 s b (v+w) = pointExteriorA31 s b v + pointExteriorA31 s b w := by
  funext i
  simp only [pointExteriorA31, pointKoszulReducedMatrix31, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pointExteriorC31_at (z : Leg I → R) (i : Leg I) :
    pointExteriorC31 s z i = pointExteriorC31 s (pointExteriorMask31 (len I i+1) z) i := by
  unfold pointExteriorC31 pointKoszulReducedMatrix31
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : len I j=len I i+1
  · rw [pointExteriorMask31, if_pos h]
  · rw [pointExteriorMask31, if_neg h,
      pointAmbientContract31_slot k I i j (by omega), map_zero, mul_zero, zero_mul]

private theorem pointReducedInsertionCoeff31_slot (i j : Leg I) (h : len I i ≠ len I j+1) :
    coeffs (wedge b) i j = 0 := by
  have hz := pointWedge31_slot b i j h
  rw [pointWedge31_coeff] at hz
  have hzero := congrArg (fun z : Target k I => z 1) hz
  simpa only [AddMonoidAlgebra.single_apply, if_pos rfl, Finsupp.zero_apply] using hzero

theorem pointExteriorA31_at (z : Leg I → R) (i : Leg I) :
    pointExteriorA31 s b z i = pointExteriorA31 s b (pointExteriorMask31 (len I i-1) z) i := by
  unfold pointExteriorA31 pointKoszulReducedMatrix31
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : len I j=len I i-1
  · rw [pointExteriorMask31, if_pos h]
  · rw [pointExteriorMask31, if_neg h,
      pointReducedInsertionCoeff31_slot b i j (by omega), map_zero, mul_zero, zero_mul]

theorem pointExteriorC31_support (l : ℤ) (z : Leg I → R) (hz : PointExteriorSupport31 l z) :
    PointExteriorSupport31 (l-1) (pointExteriorC31 s z) := by
  intro i hi
  rw [pointExteriorC31_at s z i,
    pointExteriorMask31_zero_of (len I i+1) z (fun j hj => hz j (by omega)),
    pointExteriorC31_zero]
  rfl

theorem pointExteriorA31_support (l : ℤ) (z : Leg I → R) (hz : PointExteriorSupport31 l z) :
    PointExteriorSupport31 (l+1) (pointExteriorA31 s b z) := by
  intro i hi
  rw [pointExteriorA31_at s b z i,
    pointExteriorMask31_zero_of (len I i-1) z (fun j hj => hz j (by omega)),
    pointExteriorA31_zero]
  rfl

#print axioms pointExteriorMask31_support
#print axioms pointExteriorMask31_fixed
#print axioms pointExteriorC31_at
#print axioms pointExteriorA31_at
#print axioms pointExteriorC31_support
#print axioms pointExteriorA31_support
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
