import HigherReconstruction.D5GeoSpinorSupport

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorReflection
open CovariantChart
open FiniteWeighted (coverWeights)
open ReflectionCoeff (swapped)
universe u
variable {K : Type u} [Field K]

theorem paired_coeff (ell : K) (f : CoverSeries K)
    (hf : reflection f = MvPowerSeries.C ell * f) (d : Bool →₀ ℕ) :
    MvPowerSeries.coeff (swapped d) f =
      ell * MvPowerSeries.coeff d f * (-1 : K)^(d true) := by
  have h := ReflectionCoeff.reflection_coeff f d
  rw [hf,MvPowerSeries.coeff_C_mul] at h
  have hsign : ((-1 : K)^(d true))*((-1 : K)^(d true))=1 := by
    rw [←mul_pow]
    norm_num
  calc
    _ = MvPowerSeries.coeff (swapped d) f * 1 := (mul_one _).symm
    _ = (MvPowerSeries.coeff (swapped d) f * (-1 : K)^(d true)) * (-1 : K)^(d true) := by
      rw [mul_assoc,hsign]
    _ = _ := by rw [←h]

theorem reflection_slice (ell : K) (f : CoverSeries K)
    (hf : reflection f = MvPowerSeries.C ell * f) (n : ℕ) :
    reflection (CoverFiniteSlice.polynomialSlice n f : CoverSeries K) =
      MvPowerSeries.C ell * (CoverFiniteSlice.polynomialSlice n f : CoverSeries K) := by
  rw [CoverFiniteSlice.polynomialSlice_coe,CoverFiniteSlice.reflection_slice,hf,
    ←MvPowerSeries.smul_eq_C_mul,map_smul,MvPowerSeries.smul_eq_C_mul]

variable [CharZero K]

theorem strict_upper_pair (a b ell : K) (ab : a*b=1) (ha : a^2-a+1=0)
    (f : CoverSeries K) (hr : rotation a b f = -f)
    (hs : reflection f = MvPowerSeries.C ell * f)
    (d : Bool →₀ ℕ) (hd : MvPowerSeries.coeff d f ≠ 0) (hl : d true ≤ d false) :
    (∃ n : ℕ, d false = d true + 6*n+3) ∧
      MvPowerSeries.coeff (swapped d) f =
        ell * MvPowerSeries.coeff d f * (-1 : K)^(d true) := by
  have hc := (SpinorSupport.semi_support a b ab ha f).mp hr d hd
  refine ⟨⟨(d false-d true)/6,?_⟩,paired_coeff ell f hs d⟩
  omega

#print axioms paired_coeff
#print axioms reflection_slice
#print axioms strict_upper_pair
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorReflection
end
