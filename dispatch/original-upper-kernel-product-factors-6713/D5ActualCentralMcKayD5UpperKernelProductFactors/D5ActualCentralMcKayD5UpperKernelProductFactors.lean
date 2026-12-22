import D5ActualCentralMcKayD5UpperKernelAxisProduct
import D5ActualCentralMcKayD5OriginalInvariantOrbitGenerators

/-! The exact product in the original substitution coefficient kernel
factors into its ground coefficient, ab power, and the two original
sixth-power factors. No normalization of an input series is assumed. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C)
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K
local notation "T" => originalD5UpperOrbitT K
local notation "A" => originalD5UpperOrbitA K
local notation "B" => originalD5UpperOrbitB K

theorem originalD5McKayUpperVar_x_factor (i : K) :
    originalD5McKayUpperVar K i Chart.Axis.x = (C (1 / 2 : K) : U) * T * (A - B) := rfl

theorem originalD5McKayUpperVar_u_factor (i : K) :
    originalD5McKayUpperVar K i Chart.Axis.u = T ^ 2 := rfl

theorem originalD5McKayUpperVar_z_factor (i : K) :
    originalD5McKayUpperVar K i Chart.Axis.z = (C (i / 2) : U) * (A + B) := by
  change (C i : U) * C (1 / 2 : K) * (A + B) = _
  rw [← (C (σ := Bool) (R := K)).map_mul, show i * (1 / 2 : K) = i / 2 by simp [div_eq_mul_inv]]

def originalD5McKayUpperKernelScale (i : K) (d : Chart.Axis →₀ ℕ) : K :=
  (1 / 2 : K) ^ d Chart.Axis.x * (i / 2) ^ d Chart.Axis.z

theorem originalD5McKayUpperKernelProduct_factored (i : K) (d : Chart.Axis →₀ ℕ) :
    originalD5McKayUpperKernelProduct K i d =
      (C (originalD5McKayUpperKernelScale K i d) : U) *
        T ^ (2 * d Chart.Axis.u + d Chart.Axis.x) *
          ((A - B) ^ d Chart.Axis.x * (A + B) ^ d Chart.Axis.z) := by
  let nx := d Chart.Axis.x
  let nu := d Chart.Axis.u
  let nz := d Chart.Axis.z
  have hx : originalD5McKayUpperVar K i Chart.Axis.x ^ nx =
      (C ((1 / 2 : K) ^ nx) : U) * T ^ nx * (A - B) ^ nx := by
    rw [originalD5McKayUpperVar_x_factor, mul_pow, mul_pow, map_pow]
  have hu : originalD5McKayUpperVar K i Chart.Axis.u ^ nu = T ^ (2 * nu) := by
    rw [originalD5McKayUpperVar_u_factor, pow_mul]
  have hz : originalD5McKayUpperVar K i Chart.Axis.z ^ nz =
      (C ((i / 2) ^ nz) : U) * (A + B) ^ nz := by
    rw [originalD5McKayUpperVar_z_factor, mul_pow, map_pow]
  rw [originalD5McKayUpperKernelProduct_axes, hx, hu, hz, originalD5McKayUpperKernelScale,
    (C (σ := Bool) (R := K)).map_mul, pow_add T (2 * nu) nx]
  ac_rfl

#print axioms originalD5McKayUpperVar_x_factor
#print axioms originalD5McKayUpperVar_u_factor
#print axioms originalD5McKayUpperVar_z_factor
#print axioms originalD5McKayUpperKernelProduct_factored
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
