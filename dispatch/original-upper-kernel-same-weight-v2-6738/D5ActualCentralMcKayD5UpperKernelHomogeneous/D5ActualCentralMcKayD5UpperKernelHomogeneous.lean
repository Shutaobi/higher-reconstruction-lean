import D5ActualCentralMcKayD5MPSWeightedHomogeneousOps
import D5ActualCentralMcKayD5UpperKernelProductFactors
import D5ActualCentralMcKayD5UpperNormalizedLeadAddress

/-! No coefficient of the actual upper substitution kernel changes
total degree from its original lower-axis weighted degree. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X IsWeightedHomogeneous)
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K
local notation "W₁" => (fun _ : Bool => (1 : ℕ))
local notation "T" => originalD5UpperOrbitT K
local notation "A" => originalD5UpperOrbitA K
local notation "B" => originalD5UpperOrbitB K

theorem originalD5McKayUpperKernelProduct_homogeneous (i : K) (d : Chart.Axis →₀ ℕ) :
    IsWeightedHomogeneous W₁ (originalD5McKayUpperKernelProduct K i d)
      (Finsupp.weight originalD5AmbientOrbitWeight d) := by
  have ha : IsWeightedHomogeneous W₁ (X false : U) 1 := originalD5MPS_X_weightedHomogeneous K W₁ false
  have hb : IsWeightedHomogeneous W₁ (X true : U) 1 := originalD5MPS_X_weightedHomogeneous K W₁ true
  have ht : IsWeightedHomogeneous W₁ T 2 := ha.mul hb
  have hA : IsWeightedHomogeneous W₁ A 6 := originalD5MPS_pow_weightedHomogeneous K W₁ ha 6
  have hB : IsWeightedHomogeneous W₁ B 6 := originalD5MPS_pow_weightedHomogeneous K W₁ hb 6
  have hdiff : IsWeightedHomogeneous W₁ (A - B) 6 := by
    simpa only [sub_eq_add_neg] using hA.add (originalD5MPS_neg_weightedHomogeneous K W₁ hB)
  have hsum : IsWeightedHomogeneous W₁ (A + B) 6 := hA.add hB
  have hc := originalD5MPS_C_weightedHomogeneous K W₁ (originalD5McKayUpperKernelScale K i d)
  have ht' := originalD5MPS_pow_weightedHomogeneous K W₁ ht (2 * d Chart.Axis.u + d Chart.Axis.x)
  have hx' := originalD5MPS_pow_weightedHomogeneous K W₁ hdiff (d Chart.Axis.x)
  have hz' := originalD5MPS_pow_weightedHomogeneous K W₁ hsum (d Chart.Axis.z)
  rw [originalD5McKayUpperKernelProduct_factored]
  have hw : 0 + (2 * d Chart.Axis.u + d Chart.Axis.x) * 2 +
      (d Chart.Axis.x * 6 + d Chart.Axis.z * 6) = Finsupp.weight originalD5AmbientOrbitWeight d := by
    rw [originalD5AmbientOrbitWeight_read_axes]
    omega
  exact hw ▸ ((hc.mul ht').mul (hx'.mul hz'))

theorem originalD5McKayUpperCoeffKernel_weight_eq (i : K) (e : Bool →₀ ℕ)
    (d : Chart.Axis →₀ ℕ) (h : originalD5McKayUpperCoeffKernel K i e d ≠ 0) :
    Finsupp.weight W₁ e = Finsupp.weight originalD5AmbientOrbitWeight d :=
  (originalD5McKayUpperKernelProduct_homogeneous K i d) h

#print axioms originalD5McKayUpperKernelProduct_homogeneous
#print axioms originalD5McKayUpperCoeffKernel_weight_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
