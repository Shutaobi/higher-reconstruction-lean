import D5ActualCentralMcKayD5OriginalSpinRead

/-! Exact normalizations of the three marked original central
generators in the literal upper power series ring. They are used
below for finite signed pairs, not to assert that the image is closed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
universe u
variable (K : Type u) [Field K]

abbrev originalD5UpperOrbitT : D5McKayUpperRing K := X false * X true
abbrev originalD5UpperOrbitA : D5McKayUpperRing K := X false ^ 6
abbrev originalD5UpperOrbitB : D5McKayUpperRing K := X true ^ 6

local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)

def originalD5CentralOrbitU : OriginalD5DuValRing K := q (X Chart.Axis.u)

def originalD5CentralOrbitSum (i : K) : OriginalD5DuValRing K :=
  q (C (-2 * i)) * q (X Chart.Axis.z)

def originalD5CentralOrbitDiff : OriginalD5DuValRing K :=
  q (C (2 : K)) * q (X Chart.Axis.x)

variable [CharZero K] (i : K) (hi : i ^ 2 = -1)
local notation "f" => originalD5DuValMcKayRead K i hi
local notation "T" => originalD5UpperOrbitT K
local notation "A" => originalD5UpperOrbitA K
local notation "B" => originalD5UpperOrbitB K

theorem originalD5CentralOrbitU_read : f (originalD5CentralOrbitU K) = T ^ 2 :=
  originalD5DuValMcKayRead_X K i hi Chart.Axis.u

theorem originalD5CentralOrbitSum_read : f (originalD5CentralOrbitSum K i) = A + B := by
  rw [originalD5CentralOrbitSum, map_mul, originalD5DuValMcKayRead_const,
    originalD5DuValMcKayRead_X]
  change (C (-2 * i) : D5McKayUpperRing K) * (C i * C (1 / 2 : K) * (A + B)) = A + B
  have hK : (-2 * i) * i * (1 / 2 : K) = 1 := by
    calc
      _ = (-2 : K) * i ^ 2 * (1 / 2 : K) := by ring
      _ = _ := by rw [hi]; norm_num
  have hS : ((C (-2 * i) : D5McKayUpperRing K) * C i) * C (1 / 2 : K) = 1 := by
    simpa only [map_mul, map_one] using
      congrArg (fun x : K => (C x : D5McKayUpperRing K)) hK
  calc
    _ = ((C (-2 * i) : D5McKayUpperRing K) * C i * C (1 / 2 : K)) * (A + B) := by ring
    _ = _ := by rw [hS, one_mul]

theorem originalD5CentralOrbitDiff_read : f (originalD5CentralOrbitDiff K) = T * (A - B) := by
  rw [originalD5CentralOrbitDiff, map_mul, originalD5DuValMcKayRead_const,
    originalD5DuValMcKayRead_X]
  change (C (2 : K) : D5McKayUpperRing K) * (C (1 / 2 : K) * T * (A - B)) = T * (A - B)
  have hK : (2 : K) * (1 / 2 : K) = 1 := by norm_num
  have hS : (C (2 : K) : D5McKayUpperRing K) * C (1 / 2 : K) = 1 := by
    simpa only [map_mul, map_one] using
      congrArg (fun x : K => (C x : D5McKayUpperRing K)) hK
  calc
    _ = ((C (2 : K) : D5McKayUpperRing K) * C (1 / 2 : K)) * (T * (A - B)) := by ring
    _ = _ := by rw [hS, one_mul]

theorem originalD5CentralOrbitU_cubed_read : f (originalD5CentralOrbitU K ^ 3) = A * B := by
  rw [map_pow, originalD5CentralOrbitU_read K i hi, ← pow_mul]
  exact mul_pow (X false : D5McKayUpperRing K) (X true) 6

#print axioms originalD5CentralOrbitU_read
#print axioms originalD5CentralOrbitSum_read
#print axioms originalD5CentralOrbitDiff_read
#print axioms originalD5CentralOrbitU_cubed_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
