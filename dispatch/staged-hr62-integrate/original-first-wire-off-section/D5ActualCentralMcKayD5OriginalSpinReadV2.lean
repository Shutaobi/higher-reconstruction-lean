import D5ActualCentralMcKayD5OriginalUpperRead
import D5ActualCentralMcKayD5SpinCoordinates

/-! Exact read of the original marked central surface's two spin
ideals into the already fixed two-variable formal ring. The constants,
original central generators and sign are not redefined. This is the
extension-of-ideals statement, not an assertion of global McKay
identification with a chosen bundle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K]
variable (i : K) (hi : i ^ 2 = -1)

local notation "Q" => OriginalD5DuValRing K
local notation "B" => D5McKayUpperRing K
local notation "a" => (X false : D5McKayUpperRing K)
local notation "b" => (X true : D5McKayUpperRing K)
local notation "j" => (C i : D5McKayUpperRing K)
local notation "h" => (C (1 / 2 : K) : D5McKayUpperRing K)
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)
local notation "f" => originalD5DuValMcKayRead K i hi

include hi in
private theorem originalD5McKay_spin_i_sq : (C i : B) ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

variable [CharZero K]

abbrev originalD5SpinPlusGenerator : Q :=
  q (X Chart.Axis.x + C i * (X Chart.Axis.u) ^ 2)

abbrev originalD5SpinMinusGenerator : Q :=
  q (X Chart.Axis.x - C i * (X Chart.Axis.u) ^ 2)

theorem originalD5DuValMcKayRead_const (x : K) : f (q (C x)) = (C x : B) :=
  (originalD5McKayUpperAmbient K i).commutes x

private theorem originalD5McKay_spin_two_half : (2 : B) * h = 1 := by
  have hh : (2 : K) * (1 / 2) = 1 := by norm_num
  have hh' := congrArg (fun k : K => (C k : B)) hh
  simpa only [map_mul, map_ofNat, map_one] using hh'

theorem originalD5DuValMcKayRead_spinPlus :
    f (originalD5SpinPlusGenerator K i) = h * (a * b) * spinPlus a b j ^ 2 := by
  rw [originalD5SpinPlusGenerator, map_add q, map_mul q, map_pow q, map_add f, map_mul f, map_pow f,
    originalD5DuValMcKayRead_const K i hi, originalD5DuValMcKayRead_X, originalD5DuValMcKayRead_X]
  exact spinPlus_square_invariant a b j h (originalD5McKay_spin_i_sq K i hi) (originalD5McKay_spin_two_half K)

theorem originalD5DuValMcKayRead_spinMinus :
    f (originalD5SpinMinusGenerator K i) = h * (a * b) * spinMinus a b j ^ 2 := by
  rw [originalD5SpinMinusGenerator, map_sub q, map_mul q, map_pow q, map_sub f, map_mul f, map_pow f,
    originalD5DuValMcKayRead_const K i hi, originalD5DuValMcKayRead_X, originalD5DuValMcKayRead_X]
  exact spinMinus_square_invariant a b j h (originalD5McKay_spin_i_sq K i hi) (originalD5McKay_spin_two_half K)

theorem originalD5DuValMcKayRead_z_spin_product :
    f (q (X Chart.Axis.z)) = (j * h) * (spinPlus a b j * spinMinus a b j) := by
  rw [spin_product a b j (originalD5McKay_spin_i_sq K i hi)]
  exact originalD5DuValMcKayRead_X K i hi Chart.Axis.z

#print axioms originalD5DuValMcKayRead_spinPlus
#print axioms originalD5DuValMcKayRead_spinMinus
#print axioms originalD5DuValMcKayRead_z_spin_product
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
