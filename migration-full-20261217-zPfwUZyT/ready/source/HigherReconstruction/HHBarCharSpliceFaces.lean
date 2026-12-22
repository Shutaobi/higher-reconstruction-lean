import HigherReconstruction.HHBarCharSpliceDegree
import HigherReconstruction.HHBarCharSpliceDifferential

/-! At the ends the removed length-one pieces leave precisely
the two boundary actions; the seam's own augmentation is zero. -/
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

theorem mix_aug {v w : V k A} (hv : v ∈ AtLeast k A 2) (a : L k A)
    (hw : w ∈ AtLeast k A 2) : aug D (mix D v a w) = 0 :=
  Gauge.aug_high D (high D hv a hw)

theorem edge₁ (v : V k A) (a : L k A) (w : V k A) :
    mix D (letter (D.project v)) a w = -left D (D.mul (θ g 1 (aug D v)) a) w := by
  rw [← one_mul (letter _),mix_last,one_mul,aug,LinearMap.neg_apply,LinearMap.comp_apply,
    map_neg,theta_twice,map_neg,LinearMap.neg_apply,left_neg,neg_neg]

theorem edge₂ (v : V k A) (a : L k A) (w : V k A) :
    mix D v (-θ g 1 a) (letter (D.project w)) = right D (θ g 1 (D.mul a (aug D w))) v := by
  rw [← mul_one (letter _),mix_first,mul_one,aug,LinearMap.neg_apply,LinearMap.comp_apply,
    theta_mul,map_neg,LinearMap.neg_apply,map_neg,theta_twice,map_neg]

theorem bd_mix {v w : V k A} (hv : v ∈ AtLeast k A 2) (a : L k A) (hw : w ∈ AtLeast k A 2) :
    bd D (mix D v a w) =
      mix D (bd D v) a w - mix D (parity g v) (D.d a) w +
      mix D (parity g v) (-θ g 1 a) (bd D w) +
      left D (D.mul (θ g 1 (aug D v)) a) w -
      right D (θ g 1 (D.mul a (aug D w))) (parity g v) := by
  rw [bd_apply,D.project_long (high D hv a hw),map_zero,zero_sub,b_mix,
    bd_apply,bd_apply,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,edge₁,edge₂]
  abel

#print axioms bd_mix
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
