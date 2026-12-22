import HigherReconstruction.HRFormsVertex
import HigherReconstruction.OddRoofDRCompleted

/-! Compare the original polynomial time variable of the D–R interval with
the actual Sullivan quotient. No endpoint arcs or MC equations are assumed. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open scoped TensorProduct
open HigherReconstruction.OddRoof.CompletedInterval
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

abbrev time31 (k : Type) [Field k] : Forms k 1 := x k (0 : Fin 2) false

def poly31 (k : Type) [Field k] : Polynomial k →ₐ[k] Forms k 1 :=
  Polynomial.aeval (time31 k)

theorem vertex_poly31 (u : Fin 2) (p : Polynomial k) :
    atVertex k u (poly31 k p) = (Polynomial.aeval (if u = 0 then (1:k) else 0)) p := by
  have h : (atVertex k u).comp (poly31 k) =
      (Polynomial.aeval (if u = 0 then (1:k) else 0) : Polynomial k →ₐ[k] k) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply]
    simp only [poly31, Polynomial.aeval_X, time31, vertex_x, vertexValues, Bool.false_eq_true, if_false]
  exact DFunLike.congr_fun h p

/-- On each actual interval cut, the pullback along vertex 1/0 is old ev at
time 0/1. This is on arbitrary tensors, not only choices of representatives. -/
theorem vertex_tensor31 (u : Fin 2) (b : V ⊗[k] Polynomial k) :
    TensorProduct.rid k V
      ((point k).toLinearEquiv.toLinearMap.lTensor V
        (((pull k (fun _ : Fin 1 => u)).toLinearMap).lTensor V
          ((poly31 k).toLinearMap.lTensor V b))) =
      ev (if u = 0 then (1:k) else 0) b := by
  induction b with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul v p =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul]
    unfold ev
    rw [LinearMap.comp_apply, LinearMap.lTensor_tmul]
    change point k (pull k (fun _ : Fin 1 => u) (poly31 k p)) • v =
      TensorProduct.rid k V (v ⊗ₜ[k] (Polynomial.aeval (if u = 0 then (1:k) else 0)) p)
    rw [TensorProduct.rid_tmul, point_pull, vertex_poly31]

#print axioms vertex_poly31
#print axioms vertex_tensor31
end HigherReconstruction.HRForms.Line
end
