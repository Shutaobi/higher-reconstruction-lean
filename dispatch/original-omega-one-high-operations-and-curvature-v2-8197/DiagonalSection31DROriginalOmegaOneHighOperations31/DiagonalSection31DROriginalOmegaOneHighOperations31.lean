import HigherReconstruction.DiagonalSection31DROriginalOmegaOneTwoSlots31

/-! Output, not just input, form degree controls the actual curvature.
At Ω₁ the de Rham differential of a homogeneous e-form is zero if
e+1>1, and a product of two homogeneous forms is zero if e+f>1. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight (χ)
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]

theorem Chain.verticalPiece_omegaOne_above31 (C : Chain k) (p e : ℤ)
    (h : (1 : ℤ) < e+1) (x : (C.G p).Limit (piece k 1 e)) :
    C.verticalPart p 1 (changeForm (U:=↥(piece k 1 e)) (V:=Forms k 1) (C.G p).G (C.G p).down (piece k 1 e).subtype x) = 0 := by
  have hcomp : (d k 1).comp (piece k 1 e).subtype = 0 := by
    apply LinearMap.ext
    intro u
    change d k 1 u.val = 0
    exact u.property.diff.above h
  have hz : changeForm (U:=↥(piece k 1 e)) (V:=Forms k 1) (C.G p).G (C.G p).down
      (0 : ↥(piece k 1 e) →ₗ[k] Forms k 1) x = 0 := by
    apply Subtype.ext
    funext m
    change (changeForm (U:=↥(piece k 1 e)) (V:=Forms k 1) (C.G p).G (C.G p).down
      (0 : ↥(piece k 1 e) →ₗ[k] Forms k 1) x).val m = 0
    rw [changeForm_at, LinearMap.lTensor_zero, LinearMap.zero_apply]
  rw [Chain.verticalPart, LinearMap.smul_apply, changeForm_comp, hcomp, hz, smul_zero]

section
variable {U V B : Type} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]

theorem binary_omegaOne_above31 (q e f : ℤ) (h : (1 : ℤ) < e+f)
    (b : U →ₗ[k] V →ₗ[k] B) (x : U ⊗[k] ↥(piece k 1 e))
    (y : V ⊗[k] ↥(piece k 1 f)) : binary 1 q e f b x y = 0 := by
  induction x with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, zero_add]
  | tmul u a =>
    induction y with
    | zero => exact map_zero _
    | add _ _ ha hb => rw [map_add, ha, hb, zero_add]
    | tmul v c =>
      have hac : (a.val * c.val : Forms k 1) = 0 :=
        (Hom.times a.property c.property).above h
      rw [binary_pure, hac, TensorProduct.tmul_zero, smul_zero]
end

theorem Pair.value_omegaOne_above31 (B : Pair k) (q e f : ℤ) (h : (1 : ℤ) < e+f)
    (x : B.left.Limit (piece k 1 e)) (y : B.right.Limit (piece k 1 f)) :
    B.value q e f x y = 0 := by
  apply Subtype.ext
  funext m
  change (B.value q e f x y).val m = 0
  rw [B.value_at]
  exact binary_omegaOne_above31 q e f h (B.raw m) (x.val m) (y.val m)

#print axioms Chain.verticalPiece_omegaOne_above31
#print axioms binary_omegaOne_above31
#print axioms Pair.value_omegaOne_above31
end HigherReconstruction.HRForms
end
