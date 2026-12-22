import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutEven31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualTensorDetect31

/-! The original Ω₁ form-zero coefficient comparison by its actual
horizontal and sole binary read.  This is evaluation in a single tensor
space, not a change of original quotient/window. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k V E : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup E] [Module k E]

theorem even_fromOriginalReads31 (D : V →ₗ[k] E) (R : V →ₗ[k] V →ₗ[k] E)
    (x : V ⊗[k] Polynomial k) (H B C : E ⊗[k] Forms k 1)
    (hc : C = H + (2:k)⁻¹ • B)
    (hh : H = D.rTensor (Forms k 1) ((poly31 k).toLinearMap.lTensor V x))
    (hb : B = binary 1 0 0 0 R ((polyPiece31 k).lTensor V x) ((polyPiece31 k).lTensor V x)) :
    C = 0 ↔ D.rTensor (Polynomial k) x + (2:k)⁻¹ • bracket R x x = 0 := by
  rw [hc, hh, hb, cut_even_curvature31]
  constructor
  · intro h
    apply poly_tensor_injective31 k E
    rw [map_zero]
    exact h
  · intro h
    rw [h, map_zero]

#print axioms even_fromOriginalReads31
end HigherReconstruction.HRForms.Line
end
