import HigherReconstruction.CompletedDiagonalSpecialization
import HigherReconstruction.CompletedDiagonalSymbol

/-!
# Actual differential coefficients after restricting to the diagonal

Apply the proven quotient map on the scalars of the actual mixed-symbol
contraction. The creation weights die and the corrected contraction
weights are precisely u(F,F₁,…,Fₙ) on the original potential. These are
generator and Hessian coefficient identities, not an assertion of
acyclicity of the kernel of the resulting complex comparison.
-/

namespace HigherReconstruction.SpecializedDiagonalWeights

open MvPowerSeries CompletedDiagonalFormal CompletedDiagonalCliffordMap
open FormalDiagonalSubstitution FormalDiagonalCoordinates FormalDiagonalHessian
open FormalShiftDerivatives FormalSeriesPartial KoszulHessian
open CompletedDiagonalSpecialization LaurentEvaluateOne

noncomputable section

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [CharZero k] [DecidableEq I] in
theorem baseSpec_subst_y (G : P (Periodic k) I) :
    baseSpec (subst (y (R := Periodic k)) G) = evalSeries k G := by
  rw [← substAlgHom_apply y_ok G]
  change evalSeries k (closeHom (liftY G)) = _
  rw [close_liftY]

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem evalSeries_embed (F : P k I) : evalSeries k (embedPotential F) = F := by
  apply MvPowerSeries.ext
  intro m
  rw [evalSeries, embedPotential, coeff_map, coeff_map]
  exact evalOne_single k 0 _

omit [CharZero k] [Fintype I] in
theorem evalSeries_partial (G : P (Periodic k) I) (i : I) :
    evalSeries k (coordDeriv (R := Periodic k) i G) = coordDeriv (R := k) i (evalSeries k G) := by
  apply MvPowerSeries.ext
  intro m
  simp only [evalSeries, coeff_map, coeff_partial, map_mul, map_natCast]

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem evalSeries_smul (r : k) (G : P (Periodic k) I) :
    evalSeries k (r • G) = r • evalSeries k G := by
  simp only [Algebra.smul_def, map_mul]
  congr 1
  rw [MvPowerSeries.algebraMap_apply, evalSeries, map_C, MvPowerSeries.algebraMap_apply]
  exact congrArg MvPowerSeries.C ((evalOne k).commutes r)

omit [CharZero k] in
theorem reduced_g_weight (F : P k I) (i : Option I) :
    specialize (period * gTuple (embedPotential F) i) = diagonalWeight F i := by
  cases i with
  | none =>
    simp only [gTuple, map_mul, specialize_period, specialize_put, baseSpec_subst_y,
      evalSeries_embed, AddMonoidAlgebra.single_mul_single, add_zero, one_mul, diagonalWeight]
  | some i =>
    simp only [gTuple, map_mul, specialize_period, specialize_put, baseSpec_subst_y,
      evalSeries_partial, evalSeries_embed, AddMonoidAlgebra.single_mul_single,
      add_zero, one_mul, diagonalWeight]

theorem reduced_hessian (F : P k I) (i j : I) :
    specialize (hEntry (embedPotential F) (some i) (some j)) =
      AddMonoidAlgebra.single 0 (((2 : k)⁻¹) • coordDeriv (R := k) j (coordDeriv (R := k) i F)) := by
  rw [hEntry, specialize_put]
  change AddMonoidAlgebra.single (0 : ℤ) (evalSeries k
    (closeHom (hCoeff (k := k) i j (embedPotential F)))) = _
  rw [closeHom, substAlgHom_apply]
  have h : close (R := Periodic k) (I := I) = diagonal (R := Periodic k) := by
    funext s
    cases s <;> rfl
  rw [h, hCoeff_diagonal, evalSeries_smul, evalSeries_partial, evalSeries_partial, evalSeries_embed]

/-- This is the exact functional in `formal_endSymbol_chain`. -/
def symbolWeight (F : P k I) : Module.Dual (S k I) (Pair (S k I) (V k I)) :=
  weight period (corr (embedPotential F)) aDot ((period (k := k) (I := I)) • bTuple (embedPotential F))

omit [CharZero k] in
theorem specializes_creation_weight (F : P k I) (i : Option I) :
    specialize (symbolWeight F (Pi.single i 1, 0)) = 0 := by
  simp only [symbolWeight, weight_apply, shifted_apply, map_zero,
    smul_zero, sub_zero, LinearMap.zero_apply, add_zero, aDot, row_basis, specialize_axis]

theorem specializes_corrected_weight (F : P k I) (i : Option I) :
    specialize (symbolWeight F (0, LinearMap.proj i)) = diagonalWeight F i := by
  have h : symbolWeight F (0, LinearMap.proj i) = period * gTuple (embedPotential F) i := by
    simp only [symbolWeight, weight_apply, shifted_apply,
      zero_sub, map_neg, map_smul, LinearMap.proj_apply, corr_basis, smul_eq_mul]
    rw [bTuple_decompose]
    ring
  rw [h, reduced_g_weight]

#print axioms reduced_g_weight
#print axioms reduced_hessian
#print axioms specializes_creation_weight
#print axioms specializes_corrected_weight

end

end HigherReconstruction.SpecializedDiagonalWeights

