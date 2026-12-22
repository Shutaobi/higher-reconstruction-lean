import HigherReconstruction.DiagonalCrossPair

/-! # Passing the mixed-path homotopy to the actual point quotient -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 800000

namespace Crossing
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}
namespace Two.Cocycle
variable (c : Cocycle W t)

theorem chi (J : Gauge.Lift W E t) (v : D.bar.cycles (-1))
    (e : symbol v 1 = coeval (c.atObj false) J.v) :
    D.bar.chi (-1) (D.bar.cls (-1) (c.atObj true)) =
    D.bar.chi (-1) (D.bar.cls (-1) v) := by
  obtain ⟨H,hH,f⟩ := c.difference J
  rw [AlgebraBar.chi_mk,AlgebraBar.chi_mk]
  apply (D.bar.point_eq _ _).mpr
  refine ⟨letter H,⟨letter_grade hH,H,rfl⟩,?_⟩
  have h (x : D.bar.cycles (-1)) : letter (symbol x 1) = x.val 1 :=
    (show Form g (-1) x.val from x.property.1).empty
  change D.b (letter H) = (c.atObj true).val 1 - v.val 1
  rw [on_letter,f,← e,map_sub,h,h,neg_sub]

#print axioms chi
end Two.Cocycle
end Crossing
end HigherReconstruction.Characteristic.DiagonalBar
end
