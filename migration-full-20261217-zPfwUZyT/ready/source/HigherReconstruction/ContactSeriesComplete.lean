import HigherReconstruction.ContactSeriesOrder

/-! Exact completeness for the ordinary coordinate ideal in k[[X]], by
eventual equality of each coefficient. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Series
open Finset Finsupp Ideal MvPowerSeries

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

theorem coordinate_adic_complete :
    IsAdicComplete (coordIdeal k J) (S (k:=k) (J:=J)) where
  haus' := by
    intro f hf
    apply MvPowerSeries.ext
    intro d
    have h := hf (d.degree+1)
    rw [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top, sub_zero] at h
    have h' := coordIdeal_order h
    rw [map_zero]
    exact MvPowerSeries.coeff_of_lt_order
      ((ENat.coe_lt_coe.mpr (Nat.lt_succ_self d.degree)).trans_le h')
  prec' := by
    intro f hf
    let L : S (k:=k) (J:=J) := fun d => coeff d (f (d.degree+1))
    refine ⟨L,?_⟩
    intro n
    rw [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top, coord_mem_pow_iff]
    apply MvPowerSeries.nat_le_order
    intro d hd
    have h := hf (show d.degree+1 ≤ n by omega)
    rw [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top, coord_mem_pow_iff] at h
    have hz := MvPowerSeries.coeff_of_lt_order
      ((ENat.coe_lt_coe.mpr (Nat.lt_succ_self d.degree)).trans_le h)
    rw [map_sub, sub_eq_zero] at hz ⊢
    exact hz.symm

#print axioms coordinate_adic_complete
end HigherReconstruction.ContactFormal.Series
