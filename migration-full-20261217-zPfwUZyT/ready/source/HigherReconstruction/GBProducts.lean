import HigherReconstruction.GAArms

/-!
# All products needed to reduce words in the three-vertex arm
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



namespace Arms
variable (L : Arms B)

theorem start {j : V} {x : B} (h : L.E j * x = x) (i : V) :
    L.E i * x = if i = j then x else 0 := by
  calc
    L.E i * x = L.E i * (L.E j * x) := by rw [h]
    _ = _ := by rw [←mul_assoc,L.ortho];split <;> first | subst i;exact h | rw [zero_mul]

theorem stop {j : V} {x : B} (h : x * L.E j = x) (i : V) :
    x * L.E i = if j = i then x else 0 := by
  calc
    x * L.E i = x * L.E j * L.E i := by rw [h]
    _ = _ := by rw [mul_assoc,L.ortho];split <;> first | exact h | rw [mul_zero]

theorem vanish {i j : V} {x y : B} (hx : x * L.E i = x) (hy : L.E j * y = y)
    (hne : i ≠ j) : x * y = 0 := by
  calc
    x * y = x * L.E i * y := by rw [hx]
    _ = 0 := by rw [mul_assoc,L.start hy,if_neg hne,mul_zero]

theorem viaMinus : L.P * L.Q' = -(L.U * L.V') :=
  eq_neg_of_add_eq_zero_right L.center

theorem viaPlus : L.U * L.V' = -(L.P * L.Q') :=
  eq_neg_of_add_eq_zero_left L.center

theorem strand₁ : L.U * (L.V' * L.P) = 0 := by
  rw [←mul_assoc,L.viaPlus,neg_mul,mul_assoc,L.right,mul_zero,neg_zero]

theorem strand₂ : L.P * (L.Q' * L.U) = 0 := by
  rw [←mul_assoc,L.viaMinus,neg_mul,mul_assoc,L.left,mul_zero,neg_zero]

theorem strand₃ : L.Q' * (L.U * L.V') = 0 := by
  rw [L.viaPlus,mul_neg,←mul_assoc,L.right,zero_mul,neg_zero]

theorem strand₄ : L.V' * (L.U * L.V') = 0 := by
  rw [←mul_assoc,L.left,zero_mul]

theorem returnSrc : L.E 2 * (L.U * L.V') = L.U * L.V' := by rw [←mul_assoc,L.sU]
theorem plusSrc : L.E 3 * (L.V' * L.P) = L.V' * L.P := by rw [←mul_assoc,L.sV]
theorem minusSrc : L.E 4 * (L.Q' * L.U) = L.Q' * L.U := by rw [←mul_assoc,L.sQ]

end Arms
#print axioms Arms.start
#print axioms Arms.vanish
#print axioms Arms.strand₁
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

