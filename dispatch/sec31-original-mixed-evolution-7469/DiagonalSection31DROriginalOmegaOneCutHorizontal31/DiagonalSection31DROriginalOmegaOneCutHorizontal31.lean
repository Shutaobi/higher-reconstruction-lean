import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutOneForm31

/-! The original coefficient differential with the negative-time wire.
Tensoring a coefficient differential with Ω₁ does not affect its signed
form degree or change the old filtered coefficient window. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open scoped TensorProduct
variable {k U V : Type} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

theorem dpoly_forget_tensor31 (y : U ⊗[k] Polynomial k) :
    (piece k 1 1).subtype.lTensor U ((dpolyPiece31 k).lTensor U y) =
      (dpoly31 k).lTensor U y := by
  induction y with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul u p => simp only [LinearMap.lTensor_tmul]; rfl

theorem cut_horizontal_negative_dt31 (d₀ : U →ₗ[k] V)
    (y : U ⊗[k] Polynomial k) :
    d₀.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U (-(dpolyPiece31 k).lTensor U y)) =
      (dpoly31 k).lTensor V (-(d₀.rTensor (Polynomial k) y)) := by
  simp only [map_neg]
  rw [dpoly_forget_tensor31]
  congr 1
  induction y with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul u p => simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

#print axioms dpoly_forget_tensor31
#print axioms cut_horizontal_negative_dt31
end HigherReconstruction.HRForms.Line
end
