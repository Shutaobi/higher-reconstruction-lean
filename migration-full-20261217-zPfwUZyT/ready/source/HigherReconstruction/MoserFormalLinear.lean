import HigherReconstruction.MoserFormalTensor

/-! Linear equations for formal points of the augmented transporter. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow
open Finset Finset.Nat Matrix
open scoped Matrix PowerSeries

variable {k V W I J : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W] [Fintype I] [Fintype J]

theorem vecSeries_map [DecidableEq I] (b : Module.Basis I k V) (c : Module.Basis J k W)
    (f : V →ₗ[k] W) (x : ℕ → V) :
    vecSeries c (fun n => f (x n)) =
      (LinearMap.toMatrix b c f).map PowerSeries.C *ᵥ vecSeries b x := by
  funext i
  apply PowerSeries.ext
  intro n
  simp only [vecSeries, PowerSeries.coeff_mk, Matrix.mulVec, Matrix.map_apply, dotProduct,
    map_sum, PowerSeries.coeff_C_mul]
  simpa only [Matrix.mulVec, dotProduct] using
    (congrFun (LinearMap.toMatrix_mulVec_repr b c f (x n)) i).symm

omit [Fintype I] in
theorem vecSeries_constant (b : Module.Basis I k V) (v : V) :
    vecSeries b (constant v) = fun i => PowerSeries.C (b.repr v i) := by
  funext i
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0 <;> simp [vecSeries, constant, PowerSeries.coeff_C, h]

omit [Fintype I] in
theorem vector_affineCoeffs (b : Module.Basis I k V) (a v : V) :
    vecSeries b (fun n => if n = 0 then a else if n = 1 then v else 0) =
      fun i => PowerSeries.C (b.repr a i) + PowerSeries.X * PowerSeries.C (b.repr v i) := by
  funext i
  apply PowerSeries.ext
  intro n
  by_cases ha : n = 0 <;> by_cases hv : n = 1 <;>
    simp [vecSeries, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ha, hv] at *

#print axioms vecSeries_map
#print axioms vector_affineCoeffs
end HigherReconstruction.Moser.FormalFlow
