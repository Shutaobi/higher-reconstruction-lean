import HigherReconstruction.DiagonalSection31DROriginalOmegaOnePolynomialDifferential31
import HigherReconstruction.HRFormsBinary

/-! Exact degree-zero and degree-one insertions of the old polynomial
interval into the actual form tensors. The vertical comparison is on the
whole tensor at each cut, before choosing an MC element. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open scoped TensorProduct
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def polyPiece31 (k : Type) [Field k] : Polynomial k →ₗ[k] piece k 1 0 :=
  (poly31 k).toLinearMap.codRestrict (piece k 1 0) poly_hom31

def dpoly31 (k : Type) [Field k] : Polynomial k →ₗ[k] Forms k 1 :=
  ((LinearMap.mul k (Forms k 1)).flip (dtime31 k)).comp (poly31 k).toLinearMap

theorem dpoly_hom31 (p : Polynomial k) : Hom 1 (dpoly31 k p) := by
  change Hom 1 (poly31 k p * dtime31 k)
  exact Hom.times (poly_hom31 p) (Hom.form (0 : Fin 2))

def dpolyPiece31 (k : Type) [Field k] : Polynomial k →ₗ[k] piece k 1 1 :=
  (dpoly31 k).codRestrict (piece k 1 1) dpoly_hom31

theorem vertical_even_tensor31 (b : V ⊗[k] Polynomial k) :
    (d k 1).lTensor V ((poly31 k).toLinearMap.lTensor V b) =
      (dpoly31 k).lTensor V (Polynomial.derivative.lTensor V b) := by
  induction b with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul v p =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    exact congrArg (fun a : Forms k 1 => v ⊗ₜ[k] a) (d_poly31 p)

theorem vertex_odd_tensor31 (u : Fin 2) (b : V ⊗[k] Polynomial k) :
    (pullPiece k (n:=1) (m:=0) (fun _ : Fin 1 => u) 1).lTensor V
      ((dpolyPiece31 k).lTensor V b) = 0 := by
  induction b with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul v p =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    have hz : pullPiece k (n:=1) (m:=0) (fun _ : Fin 1 => u) 1 (dpolyPiece31 k p) = 0 := by
      apply Subtype.ext
      apply (point k).injective
      change point k (pull k (fun _ : Fin 1 => u) (dpoly31 k p)) = point k 0
      rw [point_pull, map_zero]
      exact Hom.vertex (dpoly_hom31 p) (by decide) u
    rw [hz, TensorProduct.tmul_zero]

#print axioms dpoly_hom31
#print axioms vertical_even_tensor31
#print axioms vertex_odd_tensor31
end HigherReconstruction.HRForms.Line
end
