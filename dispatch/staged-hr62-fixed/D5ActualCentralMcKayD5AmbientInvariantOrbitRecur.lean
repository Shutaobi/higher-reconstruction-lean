import D5ActualCentralMcKayD5OriginalUpperRead

/-! Representatives in the actual original ambient formal ring,
using exactly the x/u/z coordinates of the central substitution.
They are defined before the quotient and before any infinite sum. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
universe u
variable (K : Type u) [Field K]
local notation "R" => Chart.Ring3 K

def originalD5AmbientOrbitU : R := X Chart.Axis.u

def originalD5AmbientOrbitSum (i : K) : R :=
  C (-2 * i) * X Chart.Axis.z

def originalD5AmbientOrbitDiff : R := C (2 : K) * X Chart.Axis.x

def originalD5AmbientOrbitRecur (i : K) (a₀ a₁ : R) : ℕ → R
  | 0 => a₀
  | 1 => a₁
  | k + 2 =>
    originalD5AmbientOrbitSum K i * originalD5AmbientOrbitRecur i a₀ a₁ (k + 1) -
      originalD5AmbientOrbitU K ^ 3 * originalD5AmbientOrbitRecur i a₀ a₁ k

theorem originalD5AmbientOrbitRecur_step (i : K) (a₀ a₁ : R) (k : ℕ) :
    originalD5AmbientOrbitRecur K i a₀ a₁ (k + 2) =
      originalD5AmbientOrbitSum K i * originalD5AmbientOrbitRecur K i a₀ a₁ (k + 1) -
        originalD5AmbientOrbitU K ^ 3 * originalD5AmbientOrbitRecur K i a₀ a₁ k := rfl

def originalD5AmbientOrbitPlus (i : K) : ℕ → R :=
  originalD5AmbientOrbitRecur K i 2 (originalD5AmbientOrbitSum K i)

def originalD5AmbientOrbitMinus (i : K) : ℕ → R :=
  originalD5AmbientOrbitRecur K i 0 (originalD5AmbientOrbitDiff K)

def originalD5AmbientOrbitEvenLift (i : K) (m k : ℕ) : R :=
  originalD5AmbientOrbitU K ^ m * originalD5AmbientOrbitPlus K i k

def originalD5AmbientOrbitOddLift (i : K) (m k : ℕ) : R :=
  originalD5AmbientOrbitU K ^ m * originalD5AmbientOrbitMinus K i k

#print axioms originalD5AmbientOrbitRecur_step
#print axioms originalD5AmbientOrbitEvenLift
#print axioms originalD5AmbientOrbitOddLift
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
