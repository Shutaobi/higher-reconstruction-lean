import D5GeoKMW4NativeSpecialization
import D5GeoKMW4ActualProductUniversal

/-!
Exact compatibility on the native A3–A4 original ambient overlap.
In the genuine A3 principal open, the same W4 ratios are ξ₁=ℓ₂p₃,
ξ₂=p₃, ξ₃=q₃⁻¹, η₄=q₃ℓ₄. This verifies the other adjacent leg to W4
on all literal ambient coordinates, using the actual accepted A34
reverse map, with neither Pᵥ invertibility nor a global scheme placeholder.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance native34ThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance native34ThirdSelf : Module (ThirdPivot c i) (ThirdPivot c i) :=
  @Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))
local instance native34ThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (native34ThirdSelf c i).toDistribMulAction
local instance native34FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance native34FourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance native34FourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (native34FourthSelf c i).toDistribMulAction

private def w4OldRatioOnA4Prev : W4ProjectiveRatio → FourthPreviousOpen c i
  | .xi1 => three34Open c i (fourthPivotP c i) * three34Coeff c i (headFactor c i 1) *
      three34Coeff c i (headFactor c i 2)
  | .xi2 => three34Open c i (fourthPivotP c i) * three34Coeff c i (headFactor c i 2)
  | .xi3 => three34Open c i (fourthPivotP c i)
  | .eta4 => three34Open c i (fourthPivotQ c i)

def w4OldRatioOnA3 : W4ProjectiveRatio → ThirdNextOpen c i
  | .xi1 => two34Open c i (thirdPivotP c i) * two34Coeff c i (headFactor c i 1)
  | .xi2 => two34Open c i (thirdPivotP c i)
  | .xi3 => two34Inv c i
  | .eta4 => two34Open c i (thirdPivotQ c i) * two34Coeff c i (headFactor c i 3)

def w4OldAmbientOnA4Prev : B4 K →+* FourthPreviousOpen c i :=
  (three34Open c i).comp ((w4PivotNative c i).comp (ambientToE4 K))

private theorem w4OldAmbientOnA4Prev_base (a : OldVChart K) :
    w4OldAmbientOnA4Prev c i (w4ProductOldBase K a) = three34Coeff c i (w4OldNative c i a) := by
  have h := congrArg (fun f : OldVChart K →+* FourthPivot c i => f a) (w4Native_old_square c i)
  change fourthPivotScalar c i (w4OldNative c i a) =
    w4PivotNative c i (ambientToE4 K (w4ProductOldBase K a)) at h
  exact congrArg (three34Open c i) h.symm

private theorem w4OldAmbientOnA4Prev_ratio (j : W4ProjectiveRatio) :
    w4OldAmbientOnA4Prev c i (bVar K (w4FactorLabel j)) = w4OldRatioOnA4Prev c i j := by
  change three34Open c i (w4PivotNative c i (ambientToE4 K (bVar K (w4FactorLabel j)))) = _
  rw [universal_w4_read_ratio]
  cases j
  · change three34Open c i (w4PivotNative c i (p4 K * eCoeff K (ell K 1) * eCoeff K (ell K 2))) =
      three34Open c i (fourthPivotP c i) *
        three34Open c i (fourthPivotScalar c i (headFactor c i 1)) *
        three34Open c i (fourthPivotScalar c i (headFactor c i 2))
    simp only [map_mul, w4PivotNative_P, w4PivotNative_C, w4CartanNative_ell]
  · change three34Open c i (w4PivotNative c i (p4 K * eCoeff K (ell K 2))) =
      three34Open c i (fourthPivotP c i) * three34Open c i (fourthPivotScalar c i (headFactor c i 2))
    simp only [map_mul, w4PivotNative_P, w4PivotNative_C, w4CartanNative_ell]
  · exact congrArg (three34Open c i) (w4PivotNative_P c i)
  · exact congrArg (three34Open c i) (w4PivotNative_Q c i)

private theorem a34_native_previous_corr :
    two34Inv c i * two34Coeff c i (headFactor c i 2) = two34Open c i (thirdPivotP c i) := by
  have hForward := (actual_adjacent34_coordinates c i).1
  have hBackward := (actual_adjacent34_coordinates c i).2.2.1
  calc
    _ = two34Coeff c i (headFactor c i 2) * two34Inv c i := mul_comm _ _
    _ = adjacent34ReverseHom c i
          (three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i)) := by
      rw [map_mul, (actual_adjacent34_scalars c i (headFactor c i 2)).2, hBackward]
    _ = adjacent34ReverseHom c i (actual_adjacent34_overlap c i (two34Open c i (thirdPivotP c i))) :=
      congrArg (adjacent34ReverseHom c i) hForward.symm
    _ = _ := (actual_adjacent34_overlap_inverse_exact c i).1 _

private theorem actual_a34_four_old_ratios (j : W4ProjectiveRatio) :
    adjacent34ReverseHom c i (w4OldRatioOnA4Prev c i j) = w4OldRatioOnA3 c i j := by
  have hP := (actual_adjacent34_coordinates c i).2.2.1
  have hQ := (actual_adjacent34_coordinates c i).2.2.2
  have hC (a : VChart c i) := (actual_adjacent34_scalars c i a).2
  cases j
  · calc
      _ = two34Inv c i * two34Coeff c i (headFactor c i 1) * two34Coeff c i (headFactor c i 2) := by
        simp only [w4OldRatioOnA4Prev, map_mul, hP, hC]
      _ = (two34Inv c i * two34Coeff c i (headFactor c i 2)) * two34Coeff c i (headFactor c i 1) := by
        ac_rfl
      _ = _ := by
        change (two34Inv c i * two34Coeff c i (headFactor c i 2)) *
          two34Coeff c i (headFactor c i 1) =
          two34Open c i (thirdPivotP c i) * two34Coeff c i (headFactor c i 1)
        rw [a34_native_previous_corr]
  · change adjacent34ReverseHom c i (three34Open c i (fourthPivotP c i) *
      three34Coeff c i (headFactor c i 2)) = two34Open c i (thirdPivotP c i)
    rw [map_mul, hP, hC, a34_native_previous_corr]
  · exact hP
  · exact hQ.trans (mul_comm _ _)

private def nativeA3OldBase : OldVChart K →+* ThirdNextOpen c i :=
  (two34Coeff c i).comp (w4OldNative c i)

private def nativeA3ReadFactor (j : W4ProjectiveRatio) :
    W4SingleFactor K →+* ThirdNextOpen c i :=
  MvPolynomial.eval₂Hom (nativeA3OldBase c i) (fun _ => w4OldRatioOnA3 c i j)

private theorem nativeA3ReadFactor_C (j : W4ProjectiveRatio) (a : OldVChart K) :
    nativeA3ReadFactor c i j (MvPolynomial.C a) = nativeA3OldBase c i a := by
  simp only [nativeA3ReadFactor, MvPolynomial.eval₂Hom_C]
private theorem nativeA3ReadFactor_X (j : W4ProjectiveRatio) :
    nativeA3ReadFactor c i j (MvPolynomial.X ()) = w4OldRatioOnA3 c i j := by
  simp only [nativeA3ReadFactor, MvPolynomial.eval₂Hom_X']

def w4OldAmbientOnA3 : B4 K →+* ThirdNextOpen c i :=
  w4OriginalProductLift K (nativeA3OldBase c i) (nativeA3ReadFactor c i)

theorem w4OldAmbient_a34_commutes :
    (adjacent34ReverseHom c i).comp (w4OldAmbientOnA4Prev c i) = w4OldAmbientOnA3 c i := by
  unfold w4OldAmbientOnA3
  apply w4OriginalProductLift_unique K _ _ (nativeA3ReadFactor_C c i)
  intro j
  apply MvPolynomial.ringHom_ext
  · intro a
    change adjacent34ReverseHom c i (w4OldAmbientOnA4Prev c i (w4OriginalFactor K j (MvPolynomial.C a))) =
      nativeA3ReadFactor c i j (MvPolynomial.C a)
    rw [w4OriginalFactor_C, w4OldAmbientOnA4Prev_base, nativeA3ReadFactor_C]
    exact (actual_adjacent34_scalars c i (w4OldNative c i a)).2
  · intro e
    cases e
    change adjacent34ReverseHom c i (w4OldAmbientOnA4Prev c i (w4OriginalFactor K j (MvPolynomial.X ()))) =
      nativeA3ReadFactor c i j (MvPolynomial.X ())
    rw [w4OriginalFactor_X, w4OldAmbientOnA4Prev_ratio, nativeA3ReadFactor_X]
    exact actual_a34_four_old_ratios c i j

#print axioms w4OldAmbientOnA4Prev
#print axioms w4OldAmbientOnA3
#print axioms w4OldAmbient_a34_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
