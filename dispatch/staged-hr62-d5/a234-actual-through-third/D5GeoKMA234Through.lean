import D5GeoKMA234Direct

/-!
The A₄→A₃→A₂ path on the central triple, through both actual adjacent
ratio maps.  The first A₃ path lands in the product-localized A₂; its
q₃ image is q₂ℓ₃, a unit there, so it restricts to the other A₃ principal
open before composing the A₃–A₄ reverse map. Uniqueness of localization
then gives the genuine extreme cocycle. No Pᵥ is inverted.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

local instance a234ThroughSecondRing : CommRing (Adjacent c i) :=
  Ideal.Quotient.commRing (adjacentIdeal c i)
local instance a234ThroughSecondModule : Module (Adjacent c i) (Adjacent c i) :=
  @Semiring.toModule (Adjacent c i) (Ideal.Quotient.semiring (adjacentIdeal c i))
local instance a234ThroughSecondAction : DistribMulAction (Adjacent c i) (Adjacent c i) :=
  (a234ThroughSecondModule c i).toDistribMulAction
local instance a234ThroughThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance a234ThroughThirdModule : Module (ThirdPivot c i) (ThirdPivot c i) :=
  @Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))
local instance a234ThroughThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (a234ThroughThirdModule c i).toDistribMulAction

private theorem a234InverseFrom_mul_one {R : Type u} [CommMonoid R]
    (v a b : R) (ha : v * a = 1) (hb : v * b = 1) : a = b := by
  calc
    a = (v * b) * a := by rw [hb, one_mul]
    _ = b * (v * a) := by ac_rfl
    _ = b := by rw [ha, mul_one]

private theorem a234ThroughA2_qUnit :
    IsUnit (a234DirectOpen2 c i (adjacentQ c i)) := by
  refine isUnit_of_mul_eq_one _ (a234DirectC2 c i (headFactor c i 2) * a234DirectI2 c i) ?_
  calc
    _ = a234DirectOpen2 c i (a234DirectDen2 c i) * a234DirectI2 c i := by
      change a234DirectOpen2 c i (adjacentQ c i) *
          (a234DirectOpen2 c i (adjacentScalar c i (headFactor c i 2)) * a234DirectI2 c i) =
        a234DirectOpen2 c i (adjacentQ c i * adjacentScalar c i (headFactor c i 2)) * a234DirectI2 c i
      rw [(a234DirectOpen2 c i).map_mul, mul_assoc]
    _ = 1 := a234DirectUnit2 c i

def a234ThroughA2 : SecondNextOpen c i →+* A234DirectFrom2 c i :=
  IsLocalization.Away.lift (S := SecondNextOpen c i) (g := a234DirectOpen2 c i)
    (adjacentQ c i) (a234ThroughA2_qUnit c i)

private theorem a234ThroughA2_read (a : Adjacent c i) :
    a234ThroughA2 c i (two23Open c i a) = a234DirectOpen2 c i a :=
  IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := a234DirectOpen2 c i)
    (adjacentQ c i) (a234ThroughA2_qUnit c i) a

def a234ThroughA3Raw : ThirdPivot c i →+* A234DirectFrom2 c i :=
  (a234ThroughA2 c i).comp ((adjacent23ReverseHom c i).comp (three23Open c i))

private theorem a234ThroughA3Raw_C (a : VChart c i) :
    a234ThroughA3Raw c i (thirdPivotScalar c i a) = a234DirectC2 c i a := by
  change a234ThroughA2 c i (adjacent23ReverseHom c i (three23Coeff c i a)) = _
  rw [(actual_adjacent23_scalars c i a).2]
  exact a234ThroughA2_read c i (adjacentScalar c i a)

private theorem a234ThroughA3Raw_Q :
    a234ThroughA3Raw c i (thirdPivotQ c i) = a234DirectOpen2 c i (a234DirectDen2 c i) := by
  change a234ThroughA2 c i (adjacent23ReverseHom c i (three23Open c i (thirdPivotQ c i))) = _
  rw [(actual_adjacent23_coordinates c i).2.2.2, (a234ThroughA2 c i).map_mul]
  change a234ThroughA2 c i (two23Open c i (adjacentScalar c i (headFactor c i 2))) *
      a234ThroughA2 c i (two23Open c i (adjacentQ c i)) = _
  rw [a234ThroughA2_read, a234ThroughA2_read]
  change a234DirectOpen2 c i (adjacentScalar c i (headFactor c i 2)) *
      a234DirectOpen2 c i (adjacentQ c i) =
    a234DirectOpen2 c i (adjacentQ c i * adjacentScalar c i (headFactor c i 2))
  rw [(a234DirectOpen2 c i).map_mul, mul_comm]

private theorem a234ThroughA3_qUnit : IsUnit (a234ThroughA3Raw c i (thirdPivotQ c i)) := by
  rw [a234ThroughA3Raw_Q]
  exact isUnit_of_mul_eq_one _ (a234DirectI2 c i) (a234DirectUnit2 c i)

def a234ThroughA3 : ThirdNextOpen c i →+* A234DirectFrom2 c i :=
  IsLocalization.Away.lift (S := ThirdNextOpen c i) (g := a234ThroughA3Raw c i)
    (thirdPivotQ c i) (a234ThroughA3_qUnit c i)

private theorem a234ThroughA3_read (a : ThirdPivot c i) :
    a234ThroughA3 c i (two34Open c i a) = a234ThroughA3Raw c i a :=
  IsLocalization.Away.lift_eq (S := ThirdNextOpen c i) (g := a234ThroughA3Raw c i)
    (thirdPivotQ c i) (a234ThroughA3_qUnit c i) a

private theorem a234ThroughA3_Q :
    a234ThroughA3 c i (two34Open c i (thirdPivotQ c i)) = a234DirectOpen2 c i (a234DirectDen2 c i) :=
  (a234ThroughA3_read c i (thirdPivotQ c i)).trans (a234ThroughA3Raw_Q c i)

private theorem a234ThroughA3_Inv :
    a234ThroughA3 c i (two34Inv c i) = a234DirectI2 c i := by
  have hUnit : two34Open c i (thirdPivotQ c i) * two34Inv c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := ThirdNextOpen c i) (thirdPivotQ c i)
  have hProd : a234DirectOpen2 c i (a234DirectDen2 c i) *
      a234ThroughA3 c i (two34Inv c i) = 1 := by
    rw [← a234ThroughA3_Q c i, ← (a234ThroughA3 c i).map_mul, hUnit, map_one]
  exact a234InverseFrom_mul_one _ _ _ hProd (a234DirectUnit2 c i)

/-- Actual maps through A₃; the domain still uses the original A₄ ring. -/
def a234ThroughQuot : FourthPivot c i →+* A234DirectFrom2 c i :=
  (a234ThroughA3 c i).comp ((adjacent34ReverseHom c i).comp (three34Open c i))

private theorem a234ThroughQuot_C (a : VChart c i) :
    a234ThroughQuot c i (fourthPivotScalar c i a) = a234DirectC2 c i a := by
  change a234ThroughA3 c i (adjacent34ReverseHom c i (three34Coeff c i a)) = _
  rw [(actual_adjacent34_scalars c i a).2]
  exact (a234ThroughA3_read c i (thirdPivotScalar c i a)).trans (a234ThroughA3Raw_C c i a)

private theorem a234ThroughQuot_P :
    a234ThroughQuot c i (fourthPivotP c i) = a234DirectI2 c i := by
  change a234ThroughA3 c i (adjacent34ReverseHom c i (three34Open c i (fourthPivotP c i))) = _
  rw [(actual_adjacent34_coordinates c i).2.2.1, a234ThroughA3_Inv]

private theorem a234ThroughQuot_Q :
    a234ThroughQuot c i (fourthPivotQ c i) = a234DirectQ4Value c i := by
  change a234ThroughA3 c i (adjacent34ReverseHom c i (three34Open c i (fourthPivotQ c i))) = _
  rw [(actual_adjacent34_coordinates c i).2.2.2, (a234ThroughA3 c i).map_mul, a234ThroughA3_Q]
  change a234ThroughA3 c i (two34Open c i (thirdPivotScalar c i (headFactor c i 3))) * _ = _
  rw [a234ThroughA3_read, a234ThroughA3Raw_C]
  exact mul_comm _ _

theorem actual_a234_throughQuot_equals_direct : a234ThroughQuot c i = a234DirectQuot c i := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change a234ThroughQuot c i (fourthPivotScalar c i a) =
      a234DirectQuot c i (fourthPivotScalar c i a)
    exact (a234ThroughQuot_C c i a).trans (a234DirectQuot_C c i a).symm
  · intro e
    cases e
    · change a234ThroughQuot c i (fourthPivotP c i) = a234DirectQuot c i (fourthPivotP c i)
      exact (a234ThroughQuot_P c i).trans (a234DirectQuot_P c i).symm
    · change a234ThroughQuot c i (fourthPivotQ c i) = a234DirectQuot c i (fourthPivotQ c i)
      exact (a234ThroughQuot_Q c i).trans (a234DirectQuot_Q c i).symm

/-- The independently built path through A₃ really factors through the extreme localization. -/
theorem actual_a234_through_factors :
    (a234DirectHom c i).comp (a234DirectOpen4 c i) = a234ThroughQuot c i := by
  apply RingHom.ext
  intro a
  change a234DirectHom c i (a234DirectOpen4 c i a) = a234ThroughQuot c i a
  rw [actual_a234_direct_reads, actual_a234_throughQuot_equals_direct]

/-- Every extension of the actual through-A₃ path to the extreme overlap is the direct map. -/
theorem actual_a234_ratio_cocycle (h : A234DirectFrom4 c i →+* A234DirectFrom2 c i)
    (hh : h.comp (a234DirectOpen4 c i) = a234ThroughQuot c i) : h = a234DirectHom c i :=
  IsLocalization.ringHom_ext (Submonoid.powers (a234DirectDen4 c i))
    (hh.trans (actual_a234_through_factors c i).symm)

#print axioms actual_a234_throughQuot_equals_direct
#print axioms actual_a234_through_factors
#print axioms actual_a234_ratio_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
