import HigherReconstruction.MoserFormalAlgFlow
import Mathlib.RingTheory.PowerSeries.Basic

/-! Actual matrices and vectors over k[[z]] obtained from the
coefficient-wise formal flow. Matrix multiplication is literal, not an
additional assumption about the formal integrator. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow
open Finset Finset.Nat Matrix
open scoped Matrix PowerSeries

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [Fintype I] [DecidableEq I]

def matSeries (b : Module.Basis I k V) (g : ℕ → Module.End k V) :
    Matrix I I (PowerSeries k) :=
  fun i j => PowerSeries.mk (fun n => LinearMap.toMatrixAlgEquiv b (g n) i j)

def vecSeries (b : Module.Basis I k V) (v : ℕ → V) : I → PowerSeries k :=
  fun i => PowerSeries.mk (fun n => b.repr (v n) i)

theorem matSeries_comp (b : Module.Basis I k V) (g h : ℕ → Module.End k V) :
    matSeries b (binConv compPair g h) = matSeries b g * matSeries b h := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  rw [matSeries, PowerSeries.coeff_mk, Matrix.mul_apply]
  change (LinearMap.toMatrixAlgEquiv b (∑ p ∈ antidiagonal n, (g p.1).comp (h p.2))) i j =
    PowerSeries.coeff n (∑ l, matSeries b g i l * matSeries b h l j)
  have f (a c : Module.End k V) :
      LinearMap.toMatrixAlgEquiv b (a.comp c) =
        LinearMap.toMatrixAlgEquiv b a * LinearMap.toMatrixAlgEquiv b c := map_mul _ _ _
  simp only [map_sum, Matrix.sum_apply, f, Matrix.mul_apply, PowerSeries.coeff_mul,
    matSeries, PowerSeries.coeff_mk]
  exact Finset.sum_comm

theorem vecSeries_eval (b : Module.Basis I k V) (g : ℕ → Module.End k V) (v : ℕ → V) :
    vecSeries b (binConv evalPair g v) = matSeries b g *ᵥ vecSeries b v := by
  funext i
  apply PowerSeries.ext
  intro n
  simp only [vecSeries, matSeries, PowerSeries.coeff_mk, Matrix.mulVec, dotProduct,
    map_sum, PowerSeries.coeff_mul, binConv, evalPair, LinearMap.id_coe,
    id_eq, Finsupp.finset_sum_apply]
  have h (f : Module.End k V) (x : V) :
      b.repr (f x) i = ∑ j, (LinearMap.toMatrixAlgEquiv b f i j) * b.repr x j := by
    simpa only [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct] using
      congrFun (LinearMap.toMatrix_mulVec_repr b b f x) i |>.symm
  simp only [h]
  exact Finset.sum_comm

theorem matSeries_one (b : Module.Basis I k V) :
    matSeries b (constant (1 : Module.End k V)) = 1 := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> by_cases he : i = j <;>
    simp [matSeries,constant,Matrix.one_apply,PowerSeries.coeff_one,hn,he]

variable [CharZero k]

theorem backward_inverse_matrix (b : Module.Basis I k V) (D : ℕ → Module.End k V) :
    matSeries b (backward D) * matSeries b (forward D) = 1 := by
  rw [← matSeries_comp, backward_forward, matSeries_one]

theorem backward_invertible_matrix (b : Module.Basis I k V) (D : ℕ → Module.End k V) :
    IsUnit (matSeries b (backward D)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_of_mul_eq_one _ (matSeries b (forward D)).det
  rw [← Matrix.det_mul, backward_inverse_matrix, Matrix.det_one]

theorem matrix_transport (b : Module.Basis I k V) (D : ℕ → Module.End k V)
    (v : ℕ → V) (hv : deriv (k:=k) v = binConv evalPair D v) :
    matSeries b (backward D) *ᵥ vecSeries b v = vecSeries b (constant (v 0)) := by
  rw [← vecSeries_eval, transport_invariant D v hv]

#print axioms matSeries_comp
#print axioms backward_invertible_matrix
#print axioms matrix_transport

end HigherReconstruction.Moser.FormalFlow
