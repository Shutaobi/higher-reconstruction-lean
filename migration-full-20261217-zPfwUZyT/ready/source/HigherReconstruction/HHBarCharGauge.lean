import HigherReconstruction.HHBarCharInnerRules

/-!
A gauge generator on the bar bimodule. Its commutator with bd is the
difference of the two outer actions (in suspended right convention).
For a product xy (x odd, y even) take R_y H_x − L_x H_y.
-/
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


structure Valid (D : RawDG k g) (x : L k A) (H : Op k A) : Prop where
  level : ∀ {n : ℤ} {v : V k A}, v ∈ piece k g n → H v ∈ piece k g n
  vanish : ∀ {v : V k A}, v ∈ AtLeast k A 2 → aug D (H v) = 0
  lrule : ∀ (a : L k A) {v : V k A}, v ∈ AtLeast k A 2 →
    H (left D a v) = left D a (H v)
  rrule : ∀ (a : L k A) {v : V k A}, v ∈ AtLeast k A 2 →
    H (right D a v) = right D a (H v)
  chain : ∀ {v : V k A}, v ∈ piece k g 0 →
    bd D (H v) = H (bd D v) + (left D x v + right D x v)

def two (D : RawDG k g) (x y : L k A) : Op k A :=
  (right D y).comp (odd g x) - (left D x).comp (even g y)

theorem two_apply (D : RawDG k g) (x y : L k A) (w : V k A) :
    two D x y w = right D y (odd g x w) - left D x (even g y w) := rfl

theorem aug_high (D : RawDG k g) {v : V k A} (h : v ∈ AtLeast k A 3) : aug D v = 0 := by
  rw [aug,LinearMap.neg_apply,LinearMap.comp_apply,D.project_long h,map_zero,neg_zero]

theorem valid_two (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g (-1) y ∈ D.bar.cycles (-1)) :
    Valid D (D.mul x y) (two D x y) := by
  constructor
  · intro n v h
    rw [two_apply]
    apply Submodule.sub_mem
    · exact last_grade D (q:=0) ((DG.strict_iff D.presentation _ _).mp hy).1 (odd_grade hx h)
        (add_zero n)
    · exact first_grade D (p:=1) ((DG.strict_iff D.presentation _ _).mp hx).1 (even_grade hy h)
        (by omega)
  · intro v h
    have e := odd_long g x h
    have a := even_long g y h
    have hz := (aug_compatible D y _ (atLeast_mono e (by decide : 2 ≤ 3))).2
    rw [even_theta hy,aug_high D e,map_zero,LinearMap.zero_apply] at hz
    rw [two_apply,map_sub,hz,(aug_compatible D x _ (atLeast_mono a (by decide : 2 ≤ 3))).1,
      aug_high D a,map_zero,sub_zero]
  · intro a v h
    have c : D.mul x (θ g 1 a) = D.mul a x := by
      have z := Ordered.central hx (θ g 1 a)
      rw [zero_add,theta_twice] at z
      exact z
    rw [two_apply,two_apply,odd_left _ _ _ h,even_left _ _ _ h,map_sub,
      left_right,left_comp,left_comp,c]
  · intro a v h
    have c : D.mul y a = D.mul a y := by
      have z := Ordered.central hy a
      rw [neg_add_cancel,theta_zero] at z
      exact z
    rw [two_apply,two_apply,odd_right _ _ _ h,even_right _ _ _ h,map_sub,
      left_right,right_comp,right_comp,c]
  · intro v h
    rw [two_apply,two_apply,map_sub,bd_right _ _ (odd_grade hx h).1,bd_left _ _ (even_grade hy h).1,
      strict_d hx,strict_d hy,odd_theta hx,left_zero,right_zero,left_neg,
      odd_homotopy hx h.1,even_homotopy hy h.1,gamma_piece h,sign_zero,one_smul]
    simp only [map_add,map_sub,map_neg,left_comp,right_comp,left_right]
    abel

#print axioms valid_two
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
