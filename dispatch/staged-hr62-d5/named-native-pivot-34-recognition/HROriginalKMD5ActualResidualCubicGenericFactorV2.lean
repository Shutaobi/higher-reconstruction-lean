import HigherReconstruction.D5GenericDoubleRoot

/-! The actual constant of the residual cubic at the generic
singular point is t^12 times a formal unit with constant -360.
All four normalized factors are from the exact original b_i, not
a substitute arc. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] (c : K)

def originalD5RootCoreUnit (a b d e f : ℤ) : Base K :=
  arcCore PowerSeries.C PowerSeries.X a + PowerSeries.C c * PowerSeries.X^5 *
    ((arcCore PowerSeries.C PowerSeries.X b * arcCore PowerSeries.C PowerSeries.X d) *
      (arcCore PowerSeries.C PowerSeries.X e * arcCore PowerSeries.C PowerSeries.X f))

theorem originalD5RootCoreUnit_eq (a b d e f : ℤ) :
    (rootCore PowerSeries.C PowerSeries.X c a b d e f : Base K) =
      PowerSeries.X^2 * originalD5RootCoreUnit c a b d e f := rfl

theorem originalD5RootCoreUnit_constant (a b d e f : ℤ) :
    PowerSeries.constantCoeff (originalD5RootCoreUnit c a b d e f) = (a : K) := by
  unfold originalD5RootCoreUnit
  rw [map_add, arcCore_const _ _ PowerSeries.constantCoeff_X]
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide : 5 ≠ 0),
    mul_zero, zero_mul, add_zero]

def originalD5ResidualCubicUnit : Base K :=
  let a := originalD5RootCoreUnit c 1 (-1) 2 3 4
  let b := originalD5RootCoreUnit c 2 1 (-1) 3 4
  let d := originalD5RootCoreUnit c 3 1 (-1) 2 4
  let e := originalD5RootCoreUnit c 4 1 (-1) 2 3
  (a^2 - b^2) * (a^2 - d^2) * (a^2 - e^2)

theorem originalD5ResidualCubicUnit_constant :
    PowerSeries.constantCoeff (originalD5ResidualCubicUnit c) = (-360 : K) := by
  simp only [originalD5ResidualCubicUnit, map_mul, map_sub, map_pow, originalD5RootCoreUnit_constant]
  norm_num

private theorem originalD5ResidualCubicDisk_factor :
    let a : Base K := b1 PowerSeries.C PowerSeries.X c
    let b : Base K := b3 PowerSeries.C PowerSeries.X c
    let d : Base K := b4 PowerSeries.C PowerSeries.X c
    let e : Base K := b5 PowerSeries.C PowerSeries.X c
    (a^2 - b^2) * (a^2 - d^2) * (a^2 - e^2) =
      PowerSeries.X^12 * originalD5ResidualCubicUnit c := by
  dsimp only [b1, b3, b4, b5, originalD5ResidualCubicUnit]
  simp only [originalD5RootCoreUnit_eq]
  ring

theorem originalD5ResidualCubicGeneric_factor :
    (A c - B c) * (A c - D c) * (A c - E c) =
      algebraMap (Base K) (Generic K) (PowerSeries.X^12 * originalD5ResidualCubicUnit c) := by
  rw [← originalD5ResidualCubicDisk_factor c]
  simp only [A, B, D, E, GenericDoubleRoot.sq, map_mul, map_sub]

#print axioms originalD5RootCoreUnit_constant
#print axioms originalD5ResidualCubicUnit_constant
#print axioms originalD5ResidualCubicGeneric_factor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
