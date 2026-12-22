import D5ActualCentralMcKayD5UpperThreeFactorsHomogeneous
import D5ActualCentralMcKayD5UpperKernelProductFactors
import D5ActualCentralMcKayD5UpperNormalizedLeadAddress

/-! Specialize the finite homogeneous factorization to the exact
original substitution kernel, comparing a single coefficient. -/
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
  let m := 2 * d Chart.Axis.u + d Chart.Axis.x
  let p := d Chart.Axis.x
  let r := d Chart.Axis.z
  let c := originalD5McKayUpperKernelScale K i d
  let g : U := (C c : U) * T ^ m * ((A - B) ^ p * (A + B) ^ r)
  have hx : IsWeightedHomogeneous W₁ (X false : U) 1 := originalD5MPS_X_weightedHomogeneous K W₁ false
  have hy : IsWeightedHomogeneous W₁ (X true : U) 1 := originalD5MPS_X_weightedHomogeneous K W₁ true
  have ht : IsWeightedHomogeneous W₁ T 2 := hx.mul hy
  have ha : IsWeightedHomogeneous W₁ A 6 := originalD5MPS_pow_weightedHomogeneous K W₁ hx 6
  have hb : IsWeightedHomogeneous W₁ B 6 := originalD5MPS_pow_weightedHomogeneous K W₁ hy 6
  have hg : IsWeightedHomogeneous W₁ g (0 + m * 2 + (p * 6 + r * 6)) :=
    originalD5UpperThreeFactors_homogeneous K T A B ht ha hb c m p r
  have hw : 0 + m * 2 + (p * 6 + r * 6) = Finsupp.weight originalD5AmbientOrbitWeight d := by
    rw [originalD5AmbientOrbitWeight_read_axes]
    dsimp only [m, p, r]
    omega
  intro e he
  have heq : MvPowerSeries.coeff (R := K) e (originalD5McKayUpperKernelProduct K i d) =
      MvPowerSeries.coeff (R := K) e g :=
    congrArg (fun a : U => MvPowerSeries.coeff (R := K) e a)
      (originalD5McKayUpperKernelProduct_factored K i d)
  exact (hg (fun hz => he (heq.trans hz))).trans hw

theorem originalD5McKayUpperCoeffKernel_weight_eq (i : K) (e : Bool →₀ ℕ)
    (d : Chart.Axis →₀ ℕ) (h : originalD5McKayUpperCoeffKernel K i e d ≠ 0) :
    Finsupp.weight W₁ e = Finsupp.weight originalD5AmbientOrbitWeight d :=
  (originalD5McKayUpperKernelProduct_homogeneous K i d) h

#print axioms originalD5McKayUpperKernelProduct_homogeneous
#print axioms originalD5McKayUpperCoeffKernel_weight_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
