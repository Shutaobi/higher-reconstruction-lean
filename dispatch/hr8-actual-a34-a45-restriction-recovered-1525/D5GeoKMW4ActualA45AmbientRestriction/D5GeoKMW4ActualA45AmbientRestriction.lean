import D5GeoKMW4NativeSpecialization
import D5GeoKMW4ActualProductUniversal
import D5GeoKMAdjacent45ResidualOverlap

/-!
Exact equality of the *original ambient ratio map* on the A4–A5 native
overlap. On the A5 side the four W4 ratios are independently read as the
original homogeneous coordinates (v₁/u₁, v₂/u₂, v₃/u₃, u₄/v₄):
p₅ℓ₂ℓ₃ℓ₄, p₅ℓ₃ℓ₄, p₅ℓ₄, and p₅⁻¹. The first side specializes the
actual universal B4→E4 old-coordinate map. Equality is over the same
old base and compares all four factors, not just p₄ and q₄. No Pᵥ is
inverted and no unconstructed global ambient immersion is assumed.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance native45FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance native45FourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance native45FourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (native45FourthSelf c i).toDistribMulAction
local instance native45FifthRing : CommRing (FifthPivot c i) :=
  Ideal.Quotient.commRing (fifthPivotIdeal c i)
local instance native45FifthSelf : Module (FifthPivot c i) (FifthPivot c i) :=
  @Semiring.toModule (FifthPivot c i) (Ideal.Quotient.semiring (fifthPivotIdeal c i))
local instance native45FifthAction : DistribMulAction (FifthPivot c i) (FifthPivot c i) :=
  (native45FifthSelf c i).toDistribMulAction

private def oldRatio4 : W4ProjectiveRatio → FourthNextOpen c i
  | .xi1 => a45P4 c i * a45Coeff4 c i (headFactor c i 1) * a45Coeff4 c i (headFactor c i 2)
  | .xi2 => a45P4 c i * a45Coeff4 c i (headFactor c i 2)
  | .xi3 => a45P4 c i
  | .eta4 => a45Q4 c i

/-- Read the same four W4 ratios in the original A₅ coordinates. -/
def w4OldRatioOnA5 : W4ProjectiveRatio → FifthPreviousOpen c i
  | .xi1 => a45P5 c i * a45Coeff5 c i (headFactor c i 1) * a45Coeff5 c i (headFactor c i 2) *
      a45Coeff5 c i (headFactor c i 3)
  | .xi2 => a45P5 c i * a45Coeff5 c i (headFactor c i 2) * a45Coeff5 c i (headFactor c i 3)
  | .xi3 => a45P5 c i * a45Coeff5 c i (headFactor c i 3)
  | .eta4 => a45Inv5 c i

def w4OldAmbientOnA4 : B4 K →+* FourthNextOpen c i :=
  (a45Open4 c i).comp ((w4PivotNative c i).comp (ambientToE4 K))

private theorem w4OldAmbientOnA4_base (a : OldVChart K) :
    w4OldAmbientOnA4 c i (w4ProductOldBase K a) = a45Coeff4 c i (w4OldNative c i a) := by
  have h := congrArg (fun f : OldVChart K →+* FourthPivot c i => f a) (w4Native_old_square c i)
  change fourthPivotScalar c i (w4OldNative c i a) =
    w4PivotNative c i (ambientToE4 K (w4ProductOldBase K a)) at h
  exact congrArg (a45Open4 c i) h.symm

private theorem w4OldAmbientOnA4_ratio (j : W4ProjectiveRatio) :
    w4OldAmbientOnA4 c i (bVar K (w4FactorLabel j)) = oldRatio4 c i j := by
  change a45Open4 c i (w4PivotNative c i (ambientToE4 K (bVar K (w4FactorLabel j)))) = _
  rw [universal_w4_read_ratio]
  cases j
  · change a45Open4 c i (w4PivotNative c i (p4 K * eCoeff K (ell K 1) * eCoeff K (ell K 2))) =
      a45Open4 c i (fourthPivotP c i) *
        a45Open4 c i (fourthPivotScalar c i (headFactor c i 1)) *
        a45Open4 c i (fourthPivotScalar c i (headFactor c i 2))
    simp only [map_mul, w4PivotNative_P, w4PivotNative_C, w4CartanNative_ell]
  · change a45Open4 c i (w4PivotNative c i (p4 K * eCoeff K (ell K 2))) =
      a45Open4 c i (fourthPivotP c i) * a45Open4 c i (fourthPivotScalar c i (headFactor c i 2))
    simp only [map_mul, w4PivotNative_P, w4PivotNative_C, w4CartanNative_ell]
  · exact congrArg (a45Open4 c i) (w4PivotNative_P c i)
  · exact congrArg (a45Open4 c i) (w4PivotNative_Q c i)

private theorem actual_a45_four_old_ratios (j : W4ProjectiveRatio) :
    actual_adjacent45_overlap c i (oldRatio4 c i j) = w4OldRatioOnA5 c i j := by
  have hP := (actual_adjacent45_coordinates c i).1
  have hQ := (actual_adjacent45_coordinates c i).2.1
  have hC (a : VChart c i) := (actual_adjacent45_scalars c i a).1
  cases j
  · simp only [oldRatio4, w4OldRatioOnA5, map_mul, hP, hC]
    ac_rfl
  · simp only [oldRatio4, w4OldRatioOnA5, map_mul, hP, hC]
    ac_rfl
  · change actual_adjacent45_overlap c i (a45P4 c i) =
      a45P5 c i * a45Coeff5 c i (headFactor c i 3)
    exact hP.trans (mul_comm _ _)
  · exact hQ

private def nativeA5OldBase : OldVChart K →+* FifthPreviousOpen c i :=
  (a45Coeff5 c i).comp (w4OldNative c i)

private def nativeA5ReadFactor (j : W4ProjectiveRatio) :
    W4SingleFactor K →+* FifthPreviousOpen c i :=
  MvPolynomial.eval₂Hom (nativeA5OldBase c i) (fun _ => w4OldRatioOnA5 c i j)

private theorem nativeA5ReadFactor_C (j : W4ProjectiveRatio) (a : OldVChart K) :
    nativeA5ReadFactor c i j (MvPolynomial.C a) = nativeA5OldBase c i a := by
  simp only [nativeA5ReadFactor, MvPolynomial.eval₂Hom_C]
private theorem nativeA5ReadFactor_X (j : W4ProjectiveRatio) :
    nativeA5ReadFactor c i j (MvPolynomial.X ()) = w4OldRatioOnA5 c i j := by
  simp only [nativeA5ReadFactor, MvPolynomial.eval₂Hom_X']

def w4OldAmbientOnA5 : B4 K →+* FifthPreviousOpen c i :=
  w4OriginalProductLift K (nativeA5OldBase c i) (nativeA5ReadFactor c i)

/-- The already accepted native A₄–A₅ change really restricts all the old ambient W4 functions. -/
theorem w4OldAmbient_a45_commutes :
    (actual_adjacent45_overlap c i).toRingHom.comp (w4OldAmbientOnA4 c i) =
      w4OldAmbientOnA5 c i := by
  unfold w4OldAmbientOnA5
  apply w4OriginalProductLift_unique K _ _ (nativeA5ReadFactor_C c i)
  intro j
  apply MvPolynomial.ringHom_ext
  · intro a
    change actual_adjacent45_overlap c i (w4OldAmbientOnA4 c i (w4OriginalFactor K j (MvPolynomial.C a))) =
      nativeA5ReadFactor c i j (MvPolynomial.C a)
    rw [w4OriginalFactor_C, w4OldAmbientOnA4_base, nativeA5ReadFactor_C]
    exact (actual_adjacent45_scalars c i (w4OldNative c i a)).1
  · intro e
    cases e
    change actual_adjacent45_overlap c i (w4OldAmbientOnA4 c i (w4OriginalFactor K j (MvPolynomial.X ()))) =
      nativeA5ReadFactor c i j (MvPolynomial.X ())
    rw [w4OriginalFactor_X, w4OldAmbientOnA4_ratio, nativeA5ReadFactor_X]
    exact actual_a45_four_old_ratios c i j

#print axioms w4OldAmbientOnA4
#print axioms w4OldAmbientOnA5
#print axioms w4OldAmbient_a45_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
