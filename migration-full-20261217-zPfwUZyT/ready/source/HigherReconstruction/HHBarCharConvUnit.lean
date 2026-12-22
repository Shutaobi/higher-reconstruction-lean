import HigherReconstruction.HHBarCharSymbols

/-! The empty split in deconcatenation acts by actual multiplication. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Ordered
variable {D : RawDG k g} {s r : ℤ} {x y : L k A}
set_option maxHeartbeats 1100000


theorem conv_empty_left (D : RawDG k g) (f : Co k A) {u : Co k A}
    (h : ∀ v, u v = counit k A v • x) (v : V k A) :
    conv D u f v = D.mul x (f v) := by
  induction v using by_first with
  | zero => simp
  | add v w i j => rw [map_add,i,j,map_add,map_add]
  | smul r w i => rw [map_smul,i,map_smul,map_smul]
  | empty => rw [conv_one,h,map_one (counit k A),one_smul]
  | cons a v =>
    have z : u.comp (LinearMap.mul k (V k A) (letter a)) = 0 := by
      apply LinearMap.ext
      intro w
      rw [LinearMap.comp_apply,LinearMap.mul_apply',h,map_mul,counit_letter,zero_mul,zero_smul]
      rfl
    rw [conv,LinearMap.comp_apply,LinearMap.comp_apply,deconcat_letter_mul,map_add,
      TensorProduct.map_tmul,h,map_one (counit k A),one_smul,
      ← LinearMap.comp_apply (TensorProduct.map u f) (TensorProduct.map _ _) (deconcat v),
      ← TensorProduct.map_comp,z,TensorProduct.map_zero_left,LinearMap.zero_apply,add_zero,
      TensorProduct.lift.tmul]

theorem conv_empty_right (D : RawDG k g) (f : Co k A) {u : Co k A}
    (h : ∀ v, u v = counit k A v • x) (v : V k A) :
    conv D f u v = D.mul (f v) x := by
  induction v using by_last with
  | zero => simp
  | add v w i j => rw [map_add,i,j,map_add,map_add,LinearMap.add_apply]
  | smul r w i => rw [map_smul,i,map_smul,map_smul,LinearMap.smul_apply]
  | empty => rw [conv_one,h,map_one (counit k A),one_smul]
  | snoc w a =>
    have z : u.comp (BarMarked.rightMul (letter a)) = 0 := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.comp_apply,rightMul_apply,h,map_mul,counit_letter,mul_zero,zero_smul]
      rfl
    rw [conv,LinearMap.comp_apply,LinearMap.comp_apply,deconcat_snoc,map_add,
      TensorProduct.map_tmul,h,map_one (counit k A),one_smul,
      ← LinearMap.comp_apply (TensorProduct.map f u) (TensorProduct.map _ _) (deconcat w),
      ← TensorProduct.map_comp,z,TensorProduct.map_zero_right,LinearMap.zero_apply,add_zero,
      TensorProduct.lift.tmul]

theorem conv_zero_left (D : RawDG k g) (f : Co k A) : conv D 0 f = 0 := by
  rw [conv,TensorProduct.map_zero_left,LinearMap.zero_comp,LinearMap.comp_zero]

theorem conv_zero_right (D : RawDG k g) (f : Co k A) : conv D f 0 = 0 := by
  rw [conv,TensorProduct.map_zero_right,LinearMap.zero_comp,LinearMap.comp_zero]

#print axioms conv_empty_left
#print axioms conv_empty_right
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
