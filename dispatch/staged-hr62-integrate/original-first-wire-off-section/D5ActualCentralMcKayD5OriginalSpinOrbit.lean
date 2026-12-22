import D5ActualCentralMcKayD5OriginalSpinRead
import D5ActualCentralMcKayD5SpinMonomialOrbit

/-! Specialize the finite binary-dihedral eigen-orbits to the literal
original marked D₅ formal reader. The recurrence coefficients are
the actual u and −2 i Z; either arm uses the corresponding sign of i.
This does not assert that the whole formal eigenspace is exhausted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1)

local notation "Q" => OriginalD5DuValRing K
local notation "B" => D5McKayUpperRing K
local notation "a" => (X false : D5McKayUpperRing K)
local notation "b" => (X true : D5McKayUpperRing K)
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)
local notation "f" => originalD5DuValMcKayRead K i hi

abbrev originalD5McKaySpinOrbitW : Q := q (C (-2 * i) * X Chart.Axis.z)

theorem originalD5McKaySpinOrbitW_read : f (originalD5McKaySpinOrbitW K i) = a ^ 6 + b ^ 6 := by
  have hs : i * i = -1 := by simpa only [pow_two] using hi
  have hc : ((-2 * i) * i) * (1 / 2 : K) = 1 := by
    calc
      _ = (-2 : K) * (i * i) * (1 / 2) := by ring
      _ = _ := by rw [hs]; norm_num
  have hf : ((C (-2 * i) : B) * C i) * C (1 / 2 : K) = 1 := by
    rw [← map_mul, ← map_mul, hc, map_one]
  rw [originalD5McKaySpinOrbitW, map_mul q, map_mul f,
    originalD5DuValMcKayRead_const K i hi, originalD5DuValMcKayRead_X]
  change (C (-2 * i) : B) * ((C i * C (1 / 2 : K)) * (a ^ 6 + b ^ 6)) = _
  rw [← mul_assoc, ← mul_assoc, hf, one_mul]

private theorem originalD5McKaySpinOrbitU_read : f (q (X Chart.Axis.u)) = (a * b) ^ 2 :=
  originalD5DuValMcKayRead_X K i hi Chart.Axis.u

private theorem originalD5McKaySpinOrbitSign_read (v : K) (hv : v ^ 2 = -1) :
    f (q (C v)) * f (q (C v)) = -1 := by
  rw [originalD5DuValMcKayRead_const K i hi, ← map_mul, ← pow_two, hv, map_neg, map_one]

theorem originalD5McKaySpinOrbitEven (v : K) (hv : v ^ 2 = -1) (m n : ℕ) :
    ∃ l r : Q, (a * b) ^ (2 * m) * (a ^ (6 * n + 3) + C v * b ^ (6 * n + 3)) =
      f l * spinPlus a b (C v) + f r * ((a * b) * spinMinus a b (C v)) := by
  have h := spinOrbitEven_generated f (q (X Chart.Axis.u)) (originalD5McKaySpinOrbitW K i)
    (q (C v)) a b (originalD5McKaySpinOrbitU_read K i hi)
    (originalD5McKaySpinOrbitW_read K i hi) (originalD5McKaySpinOrbitSign_read K i hi v hv) m n
  simpa only [originalD5DuValMcKayRead_const K i hi, spinPlus, spinMinus] using h

theorem originalD5McKaySpinOrbitOdd (v : K) (hv : v ^ 2 = -1) (m n : ℕ) :
    ∃ l r : Q, (a * b) ^ (2 * m + 1) * (a ^ (6 * n + 3) - C v * b ^ (6 * n + 3)) =
      f l * spinPlus a b (C v) + f r * ((a * b) * spinMinus a b (C v)) := by
  have h := spinOrbitOdd_generated f (q (X Chart.Axis.u)) (originalD5McKaySpinOrbitW K i)
    (q (C v)) a b (originalD5McKaySpinOrbitU_read K i hi)
    (originalD5McKaySpinOrbitW_read K i hi) (originalD5McKaySpinOrbitSign_read K i hi v hv) m n
  simpa only [originalD5DuValMcKayRead_const K i hi, spinPlus, spinMinus] using h

#print axioms originalD5McKaySpinOrbitW_read
#print axioms originalD5McKaySpinOrbitEven
#print axioms originalD5McKaySpinOrbitOdd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
