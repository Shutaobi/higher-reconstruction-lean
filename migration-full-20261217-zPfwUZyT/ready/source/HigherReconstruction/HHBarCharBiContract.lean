import HigherReconstruction.HHBarCharBiDifferential

/-!
The contraction is k-linear.  It is not claimed to be a bimodule
homotopy.  No hypothesis about bar exactness is used.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable {D : RawDG k g}

structure StrictUnit (D : RawDG k g) where
  e : L k A
  grade : Grade g (-1) e
  closed : D.d e = 0
  leftUnit : ∀ a, D.mul e a = a
  rightUnit : ∀ a, D.mul a e = a

namespace StrictUnit
variable (E : StrictUnit D)

theorem theta (p : ℤ) : θ g p E.e = E.e := by
  rw [theta_grade _ E.grade,neg_add_cancel,mul_zero,sign_zero,one_smul]

theorem left_unit {v : V k A} (hv : v ∈ AtLeast k A 2) : left D E.e v = v := by
  apply on_cells (P:=fun z => left D E.e z = z) v hv
  · exact map_zero _
  · intro u v h j; rw [map_add,h,j]
  · intro r u h; rw [map_smul,h]
  · intro a w b; rw [mul_assoc,left_apply,E.leftUnit]

theorem right_unit {v : V k A} (hv : v ∈ AtLeast k A 2) : right D E.e v = v := by
  apply on_cells (P:=fun z => right D E.e z = z) v hv
  · exact map_zero _
  · intro u v h j; rw [map_add,h,j]
  · intro r u h; rw [map_smul,h]
  · intro a w b; rw [right_apply,E.rightUnit]

def sectionMap : L k A →ₗ[k] V k A :=
  (BarMarked.leftMul (letter E.e)).comp (letter.comp (θ g 1))

theorem section_apply (x : L k A) :
    E.sectionMap x = letter E.e * letter (θ g 1 x) := rfl

theorem section_aug (x : L k A) : aug D (E.sectionMap x) = x := by
  rw [section_apply,← mul_one (letter E.e),aug_cell,map_one,one_smul,E.leftUnit,theta_twice]

theorem section_d (x : L k A) : bd D (E.sectionMap x) = E.sectionMap (D.d x) := by
  rw [section_apply,section_apply,← mul_one (letter E.e),bd_cell,E.closed,map_zero,
    zero_mul,zero_mul,left_one,zero_mul,D.b_zero,mul_zero,zero_mul,parity_one,
    right_one,mul_zero,E.theta,theta_d,sign_one,neg_one_smul,map_neg,mul_neg,mul_one]
  abel

theorem contract {v : V k A} (hv : v ∈ AtLeast k A 2) :
    bd D (letter E.e * v) + letter E.e * bd D v = v - E.sectionMap (aug D v) := by
  have h : D.project (letter E.e * v) = 0 := D.project_long (atLeast_mul (atLeast_letter _) hv)
  rw [bd_apply,h,map_zero,zero_sub,b_first,E.closed,map_zero,zero_mul,E.theta,E.left_unit hv,
    bd_apply,mul_sub,section_apply,aug,LinearMap.neg_apply,LinearMap.comp_apply,map_neg,
    theta_twice,map_neg,mul_neg]
  abel

#print axioms section_d
#print axioms contract
end StrictUnit
end HigherReconstruction.Characteristic.DiagonalBar
