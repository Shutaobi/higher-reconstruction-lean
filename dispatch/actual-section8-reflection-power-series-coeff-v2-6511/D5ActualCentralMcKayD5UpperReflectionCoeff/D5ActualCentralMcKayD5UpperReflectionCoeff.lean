import D5ActualCentralMcKayD5UpperReflectionMonomial

/-! The actual reflection fixes a series precisely when its two ordered
exponents are paired with the signed coefficient, on the same formal
upper ring. This comparison does not calculate its invariant ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (monomial HasSubst substAlgHom)
universe u
variable (K : Type u) [Field K]

private theorem originalD5Upper_coeff_by_substMonomials (v : Bool → D5McKayUpperRing K)
    (hv : HasSubst v) (f : D5McKayUpperRing K) (n : Bool →₀ ℕ) :
    MvPowerSeries.coeff (R := K) n (substAlgHom hv f) =
      finsum (fun d => MvPowerSeries.coeff (R := K) d f • MvPowerSeries.coeff (R := K) n (substAlgHom hv (monomial d (1 : K)))) := by
  calc
    _ = finsum (fun d => MvPowerSeries.coeff (R := K) d f • MvPowerSeries.coeff (R := K) n (d.prod fun j m => (v j) ^ m)) := by
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hv]
    _ = _ := by simp only [MvPowerSeries.substAlgHom_monomial, map_one, one_mul]

theorem originalD5UpperReflection_coeff (f : D5McKayUpperRing K) (n : Bool →₀ ℕ) :
    MvPowerSeries.coeff (R := K) n (originalD5UpperReflection K f) =
      (-1 : K) ^ (n true) * MvPowerSeries.coeff (R := K) (originalD5UpperSwapIndex n) f := by
  have hsum : MvPowerSeries.coeff (R := K) n (originalD5UpperReflection K f) =
      finsum (fun d => MvPowerSeries.coeff (R := K) d f •
        MvPowerSeries.coeff (R := K) n (originalD5UpperReflection K (monomial d (1 : K)))) := by
    unfold originalD5UpperReflection
    apply originalD5Upper_coeff_by_substMonomials
  rw [hsum, finsum_eq_single _ (originalD5UpperSwapIndex n)]
  · rw [originalD5UpperReflection_signedMonomial, originalD5UpperSwapIndex_involutive n,
      MvPowerSeries.coeff_monomial_same, originalD5UpperSwapIndex_first, smul_eq_mul, mul_comm]
  · intro d hd
    have hd' : n ≠ originalD5UpperSwapIndex d := by
      intro e
      have h := congrArg originalD5UpperSwapIndex e
      rw [originalD5UpperSwapIndex_involutive d] at h
      exact hd h.symm
    rw [originalD5UpperReflection_signedMonomial, MvPowerSeries.coeff_monomial_ne hd', smul_zero]

theorem originalD5UpperReflection_fixed_iff (f : D5McKayUpperRing K) :
    originalD5UpperReflection K f = f ↔ ∀ n : Bool →₀ ℕ,
      MvPowerSeries.coeff (R := K) n f = (-1 : K) ^ (n true) * MvPowerSeries.coeff (R := K) (originalD5UpperSwapIndex n) f := by
  constructor
  · intro h n
    calc
      _ = MvPowerSeries.coeff (R := K) n (originalD5UpperReflection K f) :=
        congrArg (fun g : D5McKayUpperRing K => MvPowerSeries.coeff (R := K) n g) h.symm
      _ = _ := originalD5UpperReflection_coeff K f n
  · intro h
    apply MvPowerSeries.ext
    intro n
    exact (originalD5UpperReflection_coeff K f n).trans (h n).symm

#print axioms originalD5UpperReflection_coeff
#print axioms originalD5UpperReflection_fixed_iff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
