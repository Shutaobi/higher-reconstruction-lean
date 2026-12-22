import HigherReconstruction.HHBarCharInner

/-! The middle insertion raises length and has zero augmentation. -/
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


theorem cell_min (a b : L k A) {w : V k A} (hw : w ∈ AtLeast k A 1) :
    letter a*w*letter b ∈ AtLeast k A 3 :=
  atLeast_mul (atLeast_mul (atLeast_letter _) hw) (atLeast_letter _)

theorem all_put (s : ℤ) (x : L k A) (w : V k A) : put g s x w ∈ AtLeast k A 1 := by
  induction w using word_ind with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | smul r w h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | add u v h j => rw [map_add]; exact Submodule.add_mem _ h j
  | basis w => exact atLeast_mono (put_min g s x w) (by omega)

theorem odd_long (g : A → ℤ) (x : L k A) {w : V k A} (h : w ∈ AtLeast k A 2) :
    odd g x w ∈ AtLeast k A 3 := by
  apply on_cells (P:=fun v => odd g x v ∈ AtLeast k A 3) w h
  · rw [map_zero];exact Submodule.zero_mem _
  · intro u v a b; rw [map_add];exact Submodule.add_mem _ a b
  · intro r v a; rw [map_smul];exact Submodule.smul_mem _ _ a
  · intro a w b; rw [odd_cell];exact cell_min _ _ (all_put _ _ _)

theorem even_long (g : A → ℤ) (x : L k A) {w : V k A} (h : w ∈ AtLeast k A 2) :
    even g x w ∈ AtLeast k A 3 := by
  apply on_cells (P:=fun v => even g x v ∈ AtLeast k A 3) w h
  · rw [map_zero];exact Submodule.zero_mem _
  · intro u v a b; rw [map_add];exact Submodule.add_mem _ a b
  · intro r v a; rw [map_smul];exact Submodule.smul_mem _ _ a
  · intro a w b; rw [even_cell];exact cell_min _ _ (all_put _ _ _)

theorem parity_flip (g : A → ℤ) (w : V k A) : parity g (parity g w) = w := by
  induction w using word_ind with
  | zero => simp
  | smul r w h => rw [map_smul,map_smul,h]
  | add u v h j => rw [map_add,map_add,h,j]
  | basis w => rw [parity_word,map_smul,parity_word,smul_smul,sign_square,one_smul]

theorem parity_b (D : RawDG k g) (w : V k A) : D.b (parity g w) = -parity g (D.b w) := by
  have e := D.form.sign 1
  rw [one_mul,sign_one,show signOp (k:=k) g 1 = parity g from by
    unfold signOp; simp] at e
  have a := LinearMap.congr_fun e w
  rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,neg_one_smul] at a
  rw [a,neg_neg]

#print axioms odd_long
#print axioms even_long
#print axioms parity_b
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
