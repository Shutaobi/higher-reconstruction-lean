import HigherReconstruction.D5GeoCoverFiniteSlice

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorSupport
open CovariantChart
open FiniteWeighted (coverWeights)
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem eigen_neg_one_iff (a b : K) (ab : a*b=1) (ha : a^2-a+1=0) (m n : ℕ) :
    a^m*b^n = -1 ↔ (m+3)%6 = n%6 := by
  have hc : a^3 = -1 := by linear_combination (a+1)*ha
  rw [← RotationSupport.eigen_one_iff a b ab ha (m+3) n, pow_add, hc]
  constructor <;> intro h <;> linear_combination -h

theorem semi_support (a b : K) (ab : a*b=1) (ha : a^2-a+1=0) (f : CoverSeries K) :
    rotation a b f = -f ↔
      ∀ d : Bool →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → (d false+3)%6 = d true%6 := by
  constructor
  · intro hf d hd
    have v := RotationCoeff.rotation_coeff a b f d
    rw [hf,map_neg] at v
    apply (eigen_neg_one_iff a b ab ha (d false) (d true)).mp
    apply mul_left_cancel₀ hd
    rw [mul_neg,mul_one,←v]
  · intro support
    apply MvPowerSeries.ext
    intro d
    rw [RotationCoeff.rotation_coeff,map_neg]
    by_cases hd : MvPowerSeries.coeff d f = 0
    · rw [hd,zero_mul,neg_zero]
    · rw [(eigen_neg_one_iff a b ab ha (d false) (d true)).mpr (support d hd),mul_neg,mul_one]

theorem finite_semi_slice (a b : K) (ab : a*b=1) (ha : a^2-a+1=0)
    (f : CoverSeries K) (hf : rotation a b f = -f) (n : ℕ) :
    ∃ p : MvPolynomial Bool K,
      (p : CoverSeries K) = MvPowerSeries.weightedHomogeneousComponent coverWeights n f ∧
      rotation a b (p : CoverSeries K) = -(p : CoverSeries K) ∧
      ∀ d : Bool →₀ ℕ, MvPolynomial.coeff d p ≠ 0 → (d false+3)%6 = d true%6 := by
  let p := CoverFiniteSlice.polynomialSlice n f
  have hp : (p : CoverSeries K) = MvPowerSeries.weightedHomogeneousComponent coverWeights n f :=
    CoverFiniteSlice.polynomialSlice_coe n f
  have hr : rotation a b (p : CoverSeries K) = -(p : CoverSeries K) := by
    rw [hp,CoverFiniteSlice.rotation_slice,hf,map_neg]
  refine ⟨p,hp,hr,?_⟩
  intro d hd
  apply (semi_support a b ab ha (p : CoverSeries K)).mp hr d
  rwa [MvPolynomial.coeff_coe]

#print axioms eigen_neg_one_iff
#print axioms semi_support
#print axioms finite_semi_slice
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorSupport
end
