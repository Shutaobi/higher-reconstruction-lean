import HigherReconstruction.HRFormsPointZero
import HigherReconstruction.HRFormsExterior

/-! The actual total-zero one-simplex has just two form degrees. This
is vanishing in the original forms submodules, with the original towers
unchanged, not a separately imposed truncation of the MC carrier. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]

theorem Tower.omegaOne_above31 (G : Tower k) (a : ℕ) (ha : 1 < a)
    (v : G.Limit (piece k 1 a)) : v = 0 := by
  apply Subtype.ext
  funext m
  change v.val m = 0
  generalize v.val m = vₘ
  induction vₘ with
  | zero => rfl
  | add _ _ h₁ h₂ => rw [h₁, h₂, zero_add]
  | tmul x y =>
    have h : y = 0 := Subtype.ext (y.property.above (by omega))
    rw [h, TensorProduct.tmul_zero]

namespace Ops
variable (A : Ops k)

theorem omegaOne_zero_above31 (z : A.Zero 1) (a : ℕ) (ha : 1 < a) : z a = 0 :=
  (A.D (-(a:ℤ)+1)).omegaOne_above31 a ha (z a)

/-- Exact extraction/assembly of the two components, without any MC
condition. Note that the coefficient degree of the exterior 1 slot is 0. -/
def omegaOneTwoSlots31 : A.Zero 1 ≃
    (A.D 1).Limit (piece k 1 0) × (A.D 0).Limit (piece k 1 1) where
  toFun z := (z 0, z 1)
  invFun p
    | 0 => p.1
    | 1 => p.2
    | _ + 2 => 0
  left_inv z := by
    funext a
    cases a with
    | zero => rfl
    | succ b =>
      cases b with
      | zero => rfl
      | succ b => exact (A.omegaOne_zero_above31 z (b+2) (by omega)).symm
  right_inv _ := rfl

#print axioms Tower.omegaOne_above31
#print axioms omegaOneTwoSlots31
end Ops
end HigherReconstruction.HRForms
end
