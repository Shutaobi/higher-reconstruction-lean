import D5GeoActualCartanCentralTjurinaCoeff

/-! Operations in the literal quotient by the actual Tjurina ideal,
not in an auxiliary multiplication model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

def normalToQuotient : (Fin 5 → K) →ₗ[K] Ring K where
  toFun v := mk K (linearNormal K v)
  map_add' a b := by
    change mk K (linearNormal K (a + b)) = mk K (linearNormal K a) + mk K (linearNormal K b)
    rw [← map_add]
    congr 1
    simp only [linearNormal, Pi.add_apply, map_add]
    ring
  map_smul' a v := by
    change mk K (linearNormal K (a • v)) = a • mk K (linearNormal K v)
    calc
      _ = mk K (MvPolynomial.C a * linearNormal K v) := by
        congr 1
        simp only [linearNormal, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      _ = _ := by
        rw [Algebra.smul_def]
        change mk K (MvPolynomial.C a * linearNormal K v) =
          mk K (MvPolynomial.C a) * mk K (linearNormal K v)
        exact map_mul _ _ _

theorem normalToQuotient_apply (v : Fin 5 → K) :
    normalToQuotient K v = mk K (linearNormal K v) := rfl

variable [CharZero K]

theorem mk_X_zero : mk K (X K) = 0 := by
  change Ideal.Quotient.mk (jacobianIdeal K) (X K) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, actualD5CentralJacobianIdeal_eq]
  exact Ideal.subset_span (by simp)

theorem mk_YZ_zero : mk K (Y K) * mk K (Z K) = 0 := by
  rw [← map_mul]
  change Ideal.Quotient.mk (jacobianIdeal K) (Y K * Z K) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, actualD5CentralJacobianIdeal_eq]
  exact Ideal.subset_span (by simp)

theorem mk_Y_four_zero : mk K (Y K) ^ 4 = 0 := by
  rw [← map_pow]
  change Ideal.Quotient.mk (jacobianIdeal K) (Y K ^ 4) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, actualD5CentralJacobianIdeal_eq]
  exact y_four_mem_normal K

theorem mk_Z_square : mk K (Z K) ^ 2 = -(4 * mk K (Y K) ^ 3) := by
  have ht : Ideal.Quotient.mk (jacobianIdeal K) (relation K) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, actualD5CentralJacobianIdeal_eq]
    exact Ideal.subset_span (by simp)
  change mk K (relation K) = 0 at ht
  have h : mk K (Z K) ^ 2 + 4 * mk K (Y K) ^ 3 = 0 := by
    simpa [relation] using ht
  calc
    _ = (mk K (Z K) ^ 2 + 4 * mk K (Y K) ^ 3) - 4 * mk K (Y K) ^ 3 := by ring
    _ = _ := by rw [h, zero_sub]

#print axioms normalToQuotient_apply
#print axioms mk_X_zero
#print axioms mk_YZ_zero
#print axioms mk_Y_four_zero
#print axioms mk_Z_square
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
