import HigherReconstruction.HHBarCharSplice

/-! Sliding an action through a seam. Adjacent actions become
products with the connecting arrow; distant ones pass through. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
variable (D : RawDG k g)
set_option maxHeartbeats 900000

theorem slide₁ (v : V k A) (a b : L k A) (w : V k A) :
    mix D (right D b v) a w = mix D v (D.mul b a) w := by
  induction v using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,LinearMap.add_apply,h,j]
  | smul r u h => simp only [map_smul,LinearMap.smul_apply,h]
  | empty => simp
  | snoc u c => rw [right_apply,mix_last,mix_last,D.assoc]

theorem slide₂ (v : V k A) (a b : L k A) (w : V k A) :
    mix D v a (left D b w) = mix D v (D.mul a b) w := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [map_add,h,j]
  | smul r u h => simp only [map_smul,h]
  | empty => simp
  | cons c w => rw [left_apply,mix_first,mix_first,D.assoc]

theorem pass₁ {v : V k A} (hv : v ∈ AtLeast k A 2) (a b : L k A) (w : V k A) :
    mix D (left D b v) a w = left D b (mix D v a w) := by
  apply on_cells (P:=fun z => mix D (left D b z) a w = left D b (mix D z a w)) v hv
  · simp
  · intro u v h j; simp only [map_add,LinearMap.add_apply,h,j]
  · intro r v h; simp only [map_smul,LinearMap.smul_apply,h]
  · intro x u y
    rw [mul_assoc (letter x),left_apply,← mul_assoc,← mul_assoc,mix_last,mix_last,
      mul_assoc,mul_assoc,left_apply]

theorem pass₂ (v : V k A) (a b : L k A) {w : V k A} (hw : w ∈ AtLeast k A 2) :
    mix D v a (right D b w) = right D b (mix D v a w) := by
  apply on_cells (P:=fun z => mix D v a (right D b z) = right D b (mix D v a z)) w hw
  · simp
  · intro u v h j; simp only [map_add,h,j]
  · intro r v h; simp only [map_smul,h]
  · intro x u y
    rw [right_apply,mul_assoc (letter x),mul_assoc (letter x),mix_first,mix_first,
      ← mul_assoc,← mul_assoc,right_apply]

#print axioms slide₁
#print axioms pass₂
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
