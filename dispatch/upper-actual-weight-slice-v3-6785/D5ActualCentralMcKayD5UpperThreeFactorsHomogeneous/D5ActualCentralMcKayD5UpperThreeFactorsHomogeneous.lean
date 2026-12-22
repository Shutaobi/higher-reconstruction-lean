import D5ActualCentralMcKayD5MPSWeightedHomogeneousOps

/-! Typed homogeneous multiplication of the three upper factors,
separated from their original-coordinate specialization. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C IsWeightedHomogeneous)
universe u
variable (K : Type u) [Field K]
local notation "U" => MvPowerSeries Bool K
local notation "W₁" => (fun _ : Bool => (1 : ℕ))

theorem originalD5UpperThreeFactors_homogeneous (t a b : U)
    (ht : IsWeightedHomogeneous W₁ t 2) (ha : IsWeightedHomogeneous W₁ a 6)
    (hb : IsWeightedHomogeneous W₁ b 6) (c : K) (m p r : ℕ) :
    IsWeightedHomogeneous W₁
      ((C c : U) * t ^ m * ((a - b) ^ p * (a + b) ^ r))
      (0 + m * 2 + (p * 6 + r * 6)) := by
  have hneg : IsWeightedHomogeneous W₁ (-b) 6 :=
    originalD5MPS_neg_weightedHomogeneous K W₁ hb
  have hdiff : IsWeightedHomogeneous W₁ (a - b) 6 :=
    (sub_eq_add_neg a b).symm ▸ (ha.add hneg)
  have hsum : IsWeightedHomogeneous W₁ (a + b) 6 := ha.add hb
  have hc : IsWeightedHomogeneous W₁ (C c : U) 0 :=
    originalD5MPS_C_weightedHomogeneous K W₁ c
  have ht' : IsWeightedHomogeneous W₁ (t ^ m) (m * 2) :=
    originalD5MPS_pow_weightedHomogeneous K W₁ ht m
  have hp' : IsWeightedHomogeneous W₁ ((a - b) ^ p) (p * 6) :=
    originalD5MPS_pow_weightedHomogeneous K W₁ hdiff p
  have hr' : IsWeightedHomogeneous W₁ ((a + b) ^ r) (r * 6) :=
    originalD5MPS_pow_weightedHomogeneous K W₁ hsum r
  have hct : IsWeightedHomogeneous W₁ ((C c : U) * t ^ m) (0 + m * 2) :=
    IsWeightedHomogeneous.mul hc ht'
  have hpr : IsWeightedHomogeneous W₁ ((a - b) ^ p * (a + b) ^ r) (p * 6 + r * 6) :=
    IsWeightedHomogeneous.mul hp' hr'
  intro d hd
  exact IsWeightedHomogeneous.mul hct hpr hd

#print axioms originalD5UpperThreeFactors_homogeneous
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
