import HigherReconstruction.D5GeoCovariantChart

/-! The actual cyclic substitution is diagonal on coefficients. No
primitive-root condition, reflection partition, or completion comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.RotationCoeff
open CovariantChart
open MvPowerSeries (coeff monomial X)
universe u
variable {K : Type u} [Field K]

private def rootAt (a b : K) : Bool → K
  | false => a
  | true => b

private theorem args_scaled (a b : K) (j : Bool) :
    rotationArgs a b j = rootAt a b j • (X j : CoverSeries K) := by
  rw [MvPowerSeries.smul_eq_C_mul]
  cases j <;> rfl

private theorem args_monomial (a b : K) (d : Bool →₀ ℕ) :
    d.prod (fun j n => (rotationArgs a b j)^n) = monomial d (a^(d false)*b^(d true)) := by
  have w : d.prod (fun j n => (rootAt a b j)^n) = a^(d false)*b^(d true) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_bool]
    change b^(d true)*a^(d false) = _
    exact mul_comm _ _
  calc
    _ = d.prod (fun j n => (rootAt a b j • (X j : CoverSeries K))^n) := by
      exact Finsupp.prod_congr (fun j _ => congrArg (fun v => v^(d j)) (args_scaled a b j))
    _ = _ := by rw [←MvPowerSeries.monomial_eq,w]

/-- Coefficient action of the literal completed diagonal substitution. -/
theorem rotation_coeff (a b : K) (f : CoverSeries K) (d : Bool →₀ ℕ) :
    MvPowerSeries.coeff d (rotation a b f) = MvPowerSeries.coeff d f * (a^(d false)*b^(d true)) := by
  rw [rotation,MvPowerSeries.coe_substAlgHom,MvPowerSeries.coeff_subst (rotation_subst a b) f d,
    finsum_eq_single _ d]
  · rw [args_monomial,MvPowerSeries.coeff_monomial_same,smul_eq_mul]
  · intro e ed
    rw [args_monomial,MvPowerSeries.coeff_monomial_ne ed.symm,smul_zero]

#print axioms rotation_coeff

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.RotationCoeff
end
