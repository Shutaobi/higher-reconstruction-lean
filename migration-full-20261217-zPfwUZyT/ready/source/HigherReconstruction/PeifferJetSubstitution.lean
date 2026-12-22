import HigherReconstruction.PeifferJetLabels

/-! # A formal disk equivalence is exactly the substitution by its variables
No continuity or coefficient extension of a completed tensor product
is supplied. Coefficients and variable sets have independent universes. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
open Characteristic.K.HExt.Polar
universe u v w z
variable {k : Type u} [Field k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
  (e : MvPowerSeries I k ≃ₐ[k] MvPowerSeries J k)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4300


omit [Fintype I] [Fintype J] in
theorem var_constant (i : I) : constantCoeff (e (X i)) = 0 := by
  by_contra ne
  have h : IsUnit (e (X i)) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ne)
  have z := h.map e.symm
  rw [AlgEquiv.symm_apply_apply,MvPowerSeries.isUnit_iff_constantCoeff,constantCoeff_X] at z
  exact not_isUnit_zero z

omit [Fintype J] in
theorem var_subst : HasSubst (fun i => e (X i)) := by
  constructor
  · intro i
    rw [var_constant]
    exact ⟨1,pow_one _⟩
  · intro d
    exact Set.toFinite _

theorem evaluated (f : MvPowerSeries I k) : e f = subst (fun i => e (X i)) f := by
  classical
  let t := substAlgHom (R:=k) (var_subst e)
  let m := coordIdeal k J
  have approx (n : ℕ) : ∀ x, e x - t x ∈ m^n := by
    induction n with
    | zero =>
      intro x
      rw [pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro x
      let a := constantCoeff x
      let y := x - C a
      have hy : constantCoeff y = 0 := by unfold y; rw [map_sub,constantCoeff_C]; exact sub_self _
      have change_var (i : I) : t (X i) = e (X i) := substAlgHom_X _ _
      have eq : e x - t x = ∑ i, e (X i) * (e (coordTail i y) - t (coordTail i y)) := by
        have eh : e (C a) = C a := e.commutes _
        have th : t (C a) = C a := t.commutes _
        calc
          _ = e y - t y := by simp only [y,map_sub,eh,th]; abel
          _ = _ := by
            conv => lhs; rw [coord_division y hy]
            simp only [map_sum,map_mul,change_var,mul_sub,Finset.sum_sub_distrib]
      rw [eq,pow_succ']
      apply Ideal.sum_mem
      intro i _
      apply Ideal.mul_mem_mul _ (ih _)
      exact (ideal_test _).mpr (by rw [MvPowerSeries.isUnit_iff_constantCoeff,var_constant]; exact not_isUnit_zero)
  letI : IsAdicComplete m (MvPowerSeries J k) := coordinate_adic_complete
  have eq : e f = t f := cut_separates (k:=k) m fun n => Ideal.Quotient.eq.mpr (approx n f)
  change e f = subst (fun i => e (X i)) f
  rw [← coe_substAlgHom (var_subst e)]
  exact eq

#print axioms evaluated
end HigherReconstruction.ContactDescent.Disk

