import HigherReconstruction.HHBarCharTotal

/-! # Bilinearity for the actual Hochschild Lie bracket on classes -/
noncomputable section
namespace HigherReconstruction.Characteristic.AlgebraBar
open BarTriangular BarCoderivation BarDesuspension HHBarMap
variable {k A : Type*} [Field k] {g : A → ℤ}
  (B : AlgebraBar k g) (p q : ℤ)

set_option maxHeartbeats 650000
abbrev bider (p q : ℤ) := B.liePart p q

theorem bider_apply (x : B.HH p) (y : B.HH q) :
    B.bider p q x y = B.bracket p q x y := rfl

theorem difference {D : Type*} [AddCommGroup D] (d : B.HH (p+q) →+ D)
    (x x' : B.cycles p) (y y' : B.cycles q) :
    d (B.bracket p q (B.cls p (x-x')) (B.cls q (y-y'))) =
      (d (B.bracket p q (B.cls p x) (B.cls q y)) -
        d (B.bracket p q (B.cls p x) (B.cls q y'))) -
      (d (B.bracket p q (B.cls p x') (B.cls q y)) -
        d (B.bracket p q (B.cls p x') (B.cls q y'))) := by
  have e : B.chainBracket p q (x-x') (y-y') =
      (B.chainBracket p q x y - B.chainBracket p q x y') -
      (B.chainBracket p q x' y - B.chainBracket p q x' y') := by
    apply Subtype.ext
    change comm p q (x.val-x'.val) (y.val-y'.val) =
      (comm p q x.val y.val - comm p q x.val y'.val) -
      (comm p q x'.val y.val - comm p q x'.val y'.val)
    rw [comm_sub_left,comm_sub_right,comm_sub_right]
  rw [B.bracket_mk,e]
  have t := map_sub d
  let f (a : B.cycles p) (c : B.cycles q) := B.bracket p q (B.cls p a) (B.cls q c)
  exact (t (f x y - f x y') (f x' y - f x' y')).trans
    (congrArg₂ (· - ·) (t (f x y) (f x y')) (t (f x' y) (f x' y')))

theorem after_sub {D : Type*} [AddCommGroup D] (d : B.HH p →+ D)
    (x y : B.cycles p) : d (B.cls p (x-y)) = d (B.cls p x) - d (B.cls p y) := by
  exact map_sub d (B.cls p x) (B.cls p y)

#print axioms bider
#print axioms difference
end HigherReconstruction.Characteristic.AlgebraBar
end
