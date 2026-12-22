import HigherReconstruction.DiagonalSection31DROriginalOmegaOneMixedAt31

/-! Native mixed Ω₁ terms after a fixed finite coefficient identification.
The identifications compare only the original maps and tensors, not the
entire dependent Pair-valued record. The identity specialization will
reuse the installed quotient, not a new quotient or form model. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open scoped TensorProduct
open HigherReconstruction.OddRoof.DiscChart.Weight (χ)
variable {k V U V' U' C C' : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup V'] [Module k V'] [AddCommGroup U'] [Module k U']
  [AddCommGroup C] [Module k C] [AddCommGroup C'] [Module k C']

/-- Transport only scalar-extended coefficient factors of the native binary map. -/
theorem binary_fixedCoefficient_read31 (a : V →ₗ[k] V') (b : U →ₗ[k] U')
    (c : C →ₗ[k] C') (R : V →ₗ[k] U →ₗ[k] C) (S : V' →ₗ[k] U' →ₗ[k] C')
    (h : ∀ v u, c (R v u) = S (a v) (b u)) (q e f : ℤ)
    (v : V ⊗[k] ↥(piece k 1 e)) (u : U ⊗[k] ↥(piece k 1 f)) :
    c.rTensor (Forms k 1) (binary 1 q e f R v u) =
      binary 1 q e f S (a.rTensor (piece k 1 e) v) (b.rTensor (piece k 1 f) u) := by
  induction v with
  | zero => simp
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul x s =>
    induction u with
    | zero => simp
    | add _ _ hp hq => simp only [map_add, hp, hq]
    | tmul y t =>
      rw [binary_pure, map_smul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, binary_pure, h]

#print axioms binary_fixedCoefficient_read31
end HigherReconstruction.HRForms.Line
end
