import HigherReconstruction.D5GeoCovariantChart

/-! The actual binary-dihedral reflection swaps exponent coordinates.
This is coefficient-level only, not a partition or invariant spanning. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.ReflectionCoeff
open CovariantChart
universe u
variable {K : Type u} [Field K]

abbrev Index := Bool →₀ ℕ

def swapped (d : Index) : Index :=
  Finsupp.single false (d true) + Finsupp.single true (d false)

@[simp] theorem swapped_false (d : Index) : swapped d false = d true := by
  simp [swapped]

@[simp] theorem swapped_true (d : Index) : swapped d true = d false := by
  simp [swapped]

@[simp] theorem swapped_twice (d : Index) : swapped (swapped d) = d := by
  ext j
  cases j <;> simp only [swapped_false,swapped_true]

private theorem reflected_product (d : Index) :
    d.prod (fun j n => (reflectionArgs (K:=K) j)^n) =
      MvPowerSeries.monomial (swapped d) ((-1:K)^(d false)) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_bool]
  change (MvPowerSeries.X false : CoverSeries K)^(d true) *
      (-(MvPowerSeries.X true : CoverSeries K))^(d false) = _
  have ne : -(MvPowerSeries.X true : CoverSeries K) =
      MvPowerSeries.C (-1:K) * MvPowerSeries.X true := by
    rw [map_neg,map_one,neg_one_mul]
  calc
    _ = MvPowerSeries.C ((-1:K)^(d false)) *
        ((MvPowerSeries.X false)^(d true)*(MvPowerSeries.X true)^(d false)) := by
      rw [ne,mul_pow,←map_pow]
      ring
    _ = _ := by
      rw [MvPowerSeries.X_pow_eq,MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial,one_mul]
      rw [←MvPowerSeries.monomial_zero_eq_C_apply,
        MvPowerSeries.monomial_mul_monomial,zero_add,mul_one,swapped]

/-- In the literal substitution τ(U,V)=(-V,U), the sign is read
from the original first exponent, hence from the target second one. -/
theorem reflection_coeff (f : CoverSeries K) (d : Index) :
    MvPowerSeries.coeff d (reflection f) =
      MvPowerSeries.coeff (swapped d) f * (-1:K)^(d true) := by
  rw [reflection,MvPowerSeries.coe_substAlgHom,MvPowerSeries.coeff_subst reflection_subst f d,
    finsum_eq_single _ (swapped d)]
  · rw [reflected_product,swapped_twice,MvPowerSeries.coeff_monomial_same,
      swapped_false,smul_eq_mul]
  · intro e ed
    have ds : d ≠ swapped e := by
      intro h
      have hh := congrArg swapped h
      exact ed (by simpa only [swapped_twice] using hh.symm)
    rw [reflected_product,MvPowerSeries.coeff_monomial_ne ds,smul_zero]

/-- Fixedness gives the signed equality for the same actual paired indices;
no hypothesis that all fixed coefficients have been partitioned is needed. -/
theorem fixed_pair_coeff (f : CoverSeries K) (hf : reflection f=f) (d : Index) :
    MvPowerSeries.coeff (swapped d) f =
      MvPowerSeries.coeff d f * (-1:K)^(d false) := by
  simpa only [hf,swapped_twice,swapped_true] using reflection_coeff f (swapped d)

#print axioms reflection_coeff
#print axioms fixed_pair_coeff

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.ReflectionCoeff
end
