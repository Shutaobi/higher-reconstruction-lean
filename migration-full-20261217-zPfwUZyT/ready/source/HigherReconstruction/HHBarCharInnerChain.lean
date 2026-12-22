import HigherReconstruction.HHBarCharInnerLong

/-! The endpoint Leibniz rule on the entire two-ended bar complex.
The outer signs come from the two suspended endpoint letters. -/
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


theorem odd_theta (hx : put g 0 x ∈ D.bar.cycles 0) : θ g 1 x = -x := by
  have h := ((DG.strict_iff D.presentation _ _).mp hx).1
  rw [theta_grade _ h,zero_add,one_mul,sign_one,neg_one_smul]

theorem even_theta (hy : put g (-1) y ∈ D.bar.cycles (-1)) : θ g 1 y = y := by
  have h := ((DG.strict_iff D.presentation _ _).mp hy).1
  rw [theta_grade _ h,neg_add_cancel,mul_zero,sign_zero,one_smul]

theorem strict_d (hy : put g s y ∈ D.bar.cycles s) : D.d y = 0 :=
  ((DG.strict_iff D.presentation _ _).mp hy).2.1

theorem odd_commutes (hx : put g 0 x ∈ D.bar.cycles 0) (w : V k A) :
    D.b (put g 0 x w) = put g 0 x (D.b w) := by
  have h := LinearMap.congr_fun (Ordered.precedes hx) w
  rwa [sign_zero,one_smul,LinearMap.comp_apply,LinearMap.comp_apply] at h

theorem even_commutes (hy : put g (-1) y ∈ D.bar.cycles (-1)) (w : V k A) :
    D.b (put g (-1) y w) = - put g (-1) y (D.b w) := by
  have h := LinearMap.congr_fun (Ordered.precedes hy) w
  rwa [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    show koszulSign k (-1) = -1 from rfl,neg_one_smul] at h

theorem odd_homotopy (hx : put g 0 x ∈ D.bar.cycles 0) {w : V k A}
    (hw : w ∈ AtLeast k A 2) :
    bd D (odd g x w) = odd g x (bd D w) +
      (left D x w + right D x (parity g w)) := by
  rw [bd_apply,D.project_long (odd_long g x hw),map_zero,zero_sub,
    bd_apply,map_sub,odd_letter,zero_sub,odd_apply,odd_apply,
    map_sub,map_sub,odd_commutes hx,b_first,b_last,odd_theta hx,strict_d hx]
  have e : left D (-x) w = -left D x w := by
    simpa only [neg_one_smul] using left_smul D (-1:k) x w
  rw [e]
  simp only [map_zero,map_neg,zero_mul,mul_zero,neg_mul,sub_zero]
  abel

theorem even_homotopy (hy : put g (-1) y ∈ D.bar.cycles (-1)) {w : V k A}
    (hw : w ∈ AtLeast k A 2) :
    bd D (even g y w) = -even g y (bd D w) +
      (left D y w - right D y w) := by
  rw [bd_apply,D.project_long (even_long g y hw),map_zero,zero_sub,
    bd_apply,map_sub,even_letter,zero_sub,even_apply,even_apply,
    map_sub,map_add,even_commutes hy,b_first,b_last,even_theta hy,strict_d hy,parity_b,parity_flip]
  simp only [map_zero,zero_mul,mul_zero,neg_mul,sub_zero]
  abel

#print axioms odd_homotopy
#print axioms even_homotopy
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
