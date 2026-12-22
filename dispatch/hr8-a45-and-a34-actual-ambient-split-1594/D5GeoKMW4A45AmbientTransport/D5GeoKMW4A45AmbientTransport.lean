import D5GeoKMW4A45AmbientReads4

/-! A45 sends all four independently written homogeneous ratios to the A5 reads. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance a45SplitTransportFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a45SplitTransportFourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a45SplitTransportFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a45SplitTransportFourthSelf c i).toDistribMulAction
local instance a45SplitTransportFifthRing : CommRing (FifthPivot c i) :=
  Ideal.Quotient.commRing (fifthPivotIdeal c i)
local instance a45SplitTransportFifthSelf : Module (FifthPivot c i) (FifthPivot c i) :=
  @Semiring.toModule (FifthPivot c i) (Ideal.Quotient.semiring (fifthPivotIdeal c i))
local instance a45SplitTransportFifthAction : DistribMulAction (FifthPivot c i) (FifthPivot c i) :=
  (a45SplitTransportFifthSelf c i).toDistribMulAction
local instance a45SplitTransportFourthOpenRing : CommRing (FourthNextOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fourthPivotQ c i)))
local instance a45SplitTransportFifthOpenRing : CommRing (FifthPreviousOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fifthPivotP c i)))

def w4OldRatioOnA5 : W4ProjectiveRatio → FifthPreviousOpen c i
  | .xi1 => a45P5 c i * a45Coeff5 c i (headFactor c i 1) * a45Coeff5 c i (headFactor c i 2) *
      a45Coeff5 c i (headFactor c i 3)
  | .xi2 => a45P5 c i * a45Coeff5 c i (headFactor c i 2) * a45Coeff5 c i (headFactor c i 3)
  | .xi3 => a45P5 c i * a45Coeff5 c i (headFactor c i 3)
  | .eta4 => a45Inv5 c i

private theorem a45_xi1_commute {S : Type*} [CommMonoid S] (a b p l : S) :
    (l * p) * a * b = p * a * b * l := by ac_rfl

private theorem a45_xi2_commute {S : Type*} [CommMonoid S] (b p l : S) :
    (l * p) * b = p * b * l := by ac_rfl

theorem w4A45AmbientRatio45 (j : W4ProjectiveRatio) :
    actual_adjacent45_overlap c i (w4A45AmbientRatio4 c i j) = w4OldRatioOnA5 c i j := by
  let F : FourthNextOpen c i →+* FifthPreviousOpen c i :=
    (actual_adjacent45_overlap c i).toRingHom
  have hP : F (a45P4 c i) =
      a45Coeff5 c i (headFactor c i 3) * a45P5 c i := (actual_adjacent45_coordinates c i).1
  have hQ : F (a45Q4 c i) = a45Inv5 c i := (actual_adjacent45_coordinates c i).2.1
  have hC (a : VChart c i) : F (a45Coeff4 c i a) = a45Coeff5 c i a :=
    (actual_adjacent45_scalars c i a).1
  change F (w4A45AmbientRatio4 c i j) = _
  cases j
  · simp only [w4A45AmbientRatio4, w4OldRatioOnA5, F.map_mul, hP, hC]
    exact a45_xi1_commute _ _ _ _
  · simp only [w4A45AmbientRatio4, w4OldRatioOnA5, F.map_mul, hP, hC]
    exact a45_xi2_commute _ _ _
  · exact hP.trans (mul_comm _ _)
  · exact hQ

#print axioms w4A45AmbientRatio45

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
