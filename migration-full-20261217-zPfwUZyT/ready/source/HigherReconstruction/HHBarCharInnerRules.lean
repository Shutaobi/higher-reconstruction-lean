import HigherReconstruction.HHBarCharInnerChain

/-! Middle insertion as a map of graded bimodules. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000


theorem odd_grade (hx : put g 0 x ∈ D.bar.cycles 0) {w : V k A} (hw : w ∈ piece k g n) :
    odd g x w ∈ piece k g n := by
  refine ⟨atLeast_mono (odd_long g x hw.1) (by decide),?_⟩
  rw [odd_apply]
  have h : Form g 0 (put g 0 x) := hx.1
  have a := letter_grade ((DG.strict_iff D.presentation _ _).mp hx).1
  exact Submodule.sub_mem _ (Submodule.sub_mem _
    (by simpa only [add_zero] using h.grade hw.2)
    (by simpa only [zero_add] using grade_mul a hw.2))
    (by simpa only [add_zero] using grade_mul hw.2 a)

theorem even_grade (hy : put g (-1) y ∈ D.bar.cycles (-1)) {w : V k A} (hw : w ∈ piece k g n) :
    even g y w ∈ piece k g (n-1) := by
  refine ⟨atLeast_mono (even_long g y hw.1) (by decide),?_⟩
  rw [even_apply,gamma_piece hw]
  have h : Form g (-1) (put g (-1) y) := hy.1
  have a := letter_grade ((DG.strict_iff D.presentation _ _).mp hy).1
  have q := Submodule.smul_mem _ (koszulSign k n) hw.2
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [show n-1-2=(-1)+(n-2) by omega];exact grade_mul a hw.2
  · rw [show n-1-2=n-2+(-1) by omega];exact grade_mul q a
  · rw [show n-1-2=n-2+(-1) by omega];exact h.grade hw.2

theorem odd_left (D : RawDG k g) (x a : L k A) {w : V k A} (hw : w ∈ AtLeast k A 2) :
    odd g x (left D a w) = left D a (odd g x w) := by
  apply on_cells (P:=fun z => odd g x (left D a z) = left D a (odd g x z)) w hw
  · simp
  · intro x y h j; rw [map_add,map_add,map_add,map_add,h,j]
  · intro r v h; rw [map_smul,map_smul,map_smul,map_smul,h]
  · intro i w j
    rw [odd_cell,mul_assoc,left_apply,←mul_assoc,odd_cell]
    simp only [mul_assoc,left_apply]

theorem odd_right (D : RawDG k g) (x a : L k A) {w : V k A} (hw : w ∈ AtLeast k A 2) :
    odd g x (right D a w) = right D a (odd g x w) := by
  apply on_cells (P:=fun z => odd g x (right D a z) = right D a (odd g x z)) w hw
  · simp
  · intro x y h j; rw [map_add,map_add,map_add,map_add,h,j]
  · intro r v h; rw [map_smul,map_smul,map_smul,map_smul,h]
  · intro i w j;rw [right_apply,odd_cell,odd_cell,right_apply]

theorem even_left (D : RawDG k g) (x a : L k A) {w : V k A} (hw : w ∈ AtLeast k A 2) :
    even g x (left D a w) = left D (θ g 1 a) (even g x w) := by
  apply on_cells (P:=fun z => even g x (left D a z) = left D (θ g 1 a) (even g x z)) w hw
  · simp
  · intro x y h j; rw [map_add,map_add,map_add,map_add,h,j]
  · intro r v h; rw [map_smul,map_smul,map_smul,map_smul,h]
  · intro i w j
    rw [even_cell,mul_assoc,left_apply,←mul_assoc,even_cell]
    simp only [mul_assoc,left_apply,theta_mul]

theorem even_right (D : RawDG k g) (x a : L k A) {w : V k A} (hw : w ∈ AtLeast k A 2) :
    even g x (right D a w) = right D a (even g x w) := by
  apply on_cells (P:=fun z => even g x (right D a z) = right D a (even g x z)) w hw
  · simp
  · intro x y h j; rw [map_add,map_add,map_add,map_add,h,j]
  · intro r v h; rw [map_smul,map_smul,map_smul,map_smul,h]
  · intro i w j;rw [right_apply,even_cell,even_cell,right_apply]

#print axioms odd_grade
#print axioms even_grade
#print axioms even_left
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
