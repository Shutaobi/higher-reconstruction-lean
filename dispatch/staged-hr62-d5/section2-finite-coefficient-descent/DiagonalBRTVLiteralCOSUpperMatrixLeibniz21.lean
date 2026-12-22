import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! The literal upper triangular 2-by-2 matrix carrier over the target
algebra. The off-diagonal multiplication formula is the twisted
Leibniz formula, with products in their original noncommutative order. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable (k : Type) [Field k] (R : Type*) [Ring R] [Algebra k R]

def cosUpperAlg21 : Subalgebra k (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {X Y} hX hY := by
    change X 1 0 = 0 at hX
    change Y 1 0 = 0 at hY
    change (X * Y) 1 0 = 0
    rw [Matrix.mul_apply,Fin.sum_univ_two,hX,hY,zero_mul,mul_zero,zero_add]
  add_mem' {X Y} hX hY := by
    change X 1 0 = 0 at hX
    change Y 1 0 = 0 at hY
    change X 1 0 + Y 1 0 = 0
    rw [hX,hY,zero_add]
  zero_mem' := rfl
  one_mem' := rfl
  algebraMap_mem' r := by
    change (algebraMap k (Matrix (Fin 2) (Fin 2) R) r) 1 0 = 0
    rw [Matrix.algebraMap_matrix_apply,if_neg (by decide : (1:Fin 2) ≠ 0)]

abbrev CosUpper21 := ↥(cosUpperAlg21 k R)

def cosUpperMk21 (x d y : R) : CosUpper21 k R :=
  ⟨fun i j => if i = 0 then if j = 0 then x else d else if j = 0 then 0 else y, rfl⟩

def cosUpperLeft21 : CosUpper21 k R →ₐ[k] R where
  toFun X := X.val 0 0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' X Y := by
    change (X.val * Y.val) 0 0 = X.val 0 0 * Y.val 0 0
    have h : Y.val 1 0 = 0 := Y.property
    rw [Matrix.mul_apply,Fin.sum_univ_two,h,mul_zero,add_zero]
  commutes' r := by
    change (algebraMap k (Matrix (Fin 2) (Fin 2) R) r) 0 0 = algebraMap k R r
    rw [Matrix.algebraMap_matrix_apply,if_pos rfl]

def cosUpperRight21 : CosUpper21 k R →ₐ[k] R where
  toFun X := X.val 1 1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' X Y := by
    change (X.val * Y.val) 1 1 = X.val 1 1 * Y.val 1 1
    have h : X.val 1 0 = 0 := X.property
    rw [Matrix.mul_apply,Fin.sum_univ_two,h,zero_mul,zero_add]
  commutes' r := by
    change (algebraMap k (Matrix (Fin 2) (Fin 2) R) r) 1 1 = algebraMap k R r
    rw [Matrix.algebraMap_matrix_apply,if_pos rfl]

def cosUpperOff21 : CosUpper21 k R →ₗ[k] R where
  toFun X := X.val 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cosUpperLeft_mk21 (x d y : R) : cosUpperLeft21 k R (cosUpperMk21 k R x d y) = x := rfl
theorem cosUpperRight_mk21 (x d y : R) : cosUpperRight21 k R (cosUpperMk21 k R x d y) = y := rfl
theorem cosUpperOff_mk21 (x d y : R) : cosUpperOff21 k R (cosUpperMk21 k R x d y) = d := rfl

theorem cosUpperOff_mul21 (X Y : CosUpper21 k R) :
    cosUpperOff21 k R (X * Y) =
      cosUpperLeft21 k R X * cosUpperOff21 k R Y +
      cosUpperOff21 k R X * cosUpperRight21 k R Y := by
  change (X.val * Y.val) 0 1 = X.val 0 0 * Y.val 0 1 + X.val 0 1 * Y.val 1 1
  rw [Matrix.mul_apply,Fin.sum_univ_two]

#print axioms cosUpperAlg21
#print axioms cosUpperLeft21
#print axioms cosUpperRight21
#print axioms cosUpperOff_mul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
