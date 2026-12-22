import HigherReconstruction.HHBarCharSpliceCross
import HigherReconstruction.HHBarCharSplice

/-! Differential of a splice. The connecting arrow is suspended,
hence the d(a) term enters positively for the internal b. -/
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

theorem b_cell (u w : V k A) (b a c : L k A) :
    D.b (mix D (u*letter b) a (letter c*w)) =
      mix D (D.b (u*letter b)) a (letter c*w) +
      mix D (parity g (u*letter b)) (D.d a) (letter c*w) +
      mix D (parity g (u*letter b)) (-θ g 1 a) (D.b (letter c*w)) := by
  rw [mix_cell,cross,b_last,b_first,b_first,parity_last]
  simp only [map_add,map_sub,map_neg,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,
    mix_last,right_apply,left_comp,mix_first,right_comp,leibniz,theta_mul,D.assoc,
    mul_neg,mul_sub,mul_add,add_mul,mul_assoc]
  abel

theorem b_mix (v : V k A) (a : L k A) (w : V k A) :
    D.b (mix D v a w) =
      mix D (D.b v) a w +
      mix D (parity g v) (D.d a) w +
      mix D (parity g v) (-θ g 1 a) (D.b w) := by
  induction v using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,LinearMap.add_apply,h,j]; abel
  | smul r u h => simp only [map_smul,LinearMap.smul_apply,h,smul_add]
  | empty => simp [D.b_zero,parity_one]
  | snoc u b =>
    induction w using by_first with
    | zero => simp
    | add v w h j => simp only [map_add,h,j]; abel
    | smul r v h => simp only [map_smul,h,smul_add]
    | empty => simp [D.b_zero]
    | cons c w => exact b_cell D u w b a c

#print axioms b_mix
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
