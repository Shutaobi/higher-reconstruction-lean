import D5GeoKMW4A45AmbientBase

/-! The four exact old ratios on the fourth pivot before interchart transport. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance a45SplitReadFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a45SplitReadFourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a45SplitReadFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a45SplitReadFourthSelf c i).toDistribMulAction
local instance a45SplitReadFifthRing : CommRing (FifthPivot c i) :=
  Ideal.Quotient.commRing (fifthPivotIdeal c i)
local instance a45SplitReadFifthSelf : Module (FifthPivot c i) (FifthPivot c i) :=
  @Semiring.toModule (FifthPivot c i) (Ideal.Quotient.semiring (fifthPivotIdeal c i))
local instance a45SplitReadFifthAction : DistribMulAction (FifthPivot c i) (FifthPivot c i) :=
  (a45SplitReadFifthSelf c i).toDistribMulAction
local instance a45SplitReadFourthOpenRing : CommRing (FourthNextOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fourthPivotQ c i)))
local instance a45SplitReadFifthOpenRing : CommRing (FifthPreviousOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fifthPivotP c i)))

def w4A45AmbientRatio4 : W4ProjectiveRatio → FourthNextOpen c i
  | .xi1 => a45P4 c i * a45Coeff4 c i (headFactor c i 1) * a45Coeff4 c i (headFactor c i 2)
  | .xi2 => a45P4 c i * a45Coeff4 c i (headFactor c i 2)
  | .xi3 => a45P4 c i
  | .eta4 => a45Q4 c i

private theorem w4A45NativeRead4_p :
    w4A45NativeRead4 c i (p4 K) = a45P4 c i :=
  congrArg (fun z : FourthPivot c i => a45Open4 c i z) (w4PivotNative_P c i)

private theorem w4A45NativeRead4_q :
    w4A45NativeRead4 c i (q4 K) = a45Q4 c i :=
  congrArg (fun z : FourthPivot c i => a45Open4 c i z) (w4PivotNative_Q c i)

private theorem w4A45NativeRead4_ell (k : Fin 5) :
    w4A45NativeRead4 c i (eCoeff K (ell K k)) = a45Coeff4 c i (headFactor c i k) := by
  change a45Open4 c i (w4PivotNative c i (eCoeff K (ell K k))) =
    a45Open4 c i (fourthPivotScalar c i (headFactor c i k))
  rw [w4PivotNative_C c i, w4CartanNative_ell c i]

theorem w4A45AmbientOnA4_ratio (j : W4ProjectiveRatio) :
    w4OldAmbientOnA4 c i (bVar K (w4FactorLabel j)) = w4A45AmbientRatio4 c i j := by
  change w4A45NativeRead4 c i (ambientToE4 K (bVar K (w4FactorLabel j))) = _
  rw [universal_w4_read_ratio]
  cases j
  · change w4A45NativeRead4 c i (p4 K * eCoeff K (ell K 1) * eCoeff K (ell K 2)) =
      w4A45AmbientRatio4 c i .xi1
    rw [(w4A45NativeRead4 c i).map_mul, (w4A45NativeRead4 c i).map_mul,
      w4A45NativeRead4_p c i, w4A45NativeRead4_ell c i 1, w4A45NativeRead4_ell c i 2] <;> rfl
  · change w4A45NativeRead4 c i (p4 K * eCoeff K (ell K 2)) = w4A45AmbientRatio4 c i .xi2
    rw [(w4A45NativeRead4 c i).map_mul, w4A45NativeRead4_p c i, w4A45NativeRead4_ell c i 2] <;> rfl
  · exact w4A45NativeRead4_p c i
  · exact w4A45NativeRead4_q c i

#print axioms w4A45AmbientOnA4_ratio

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
