import HigherReconstruction.BarDesuspension

/-! Literal inverse suspension on the original arity-three coefficient.
All scalars are in the actual field, including characteristic two. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarVariation
variable {k J Q : Type*} [Field k] [AddCommGroup Q] [Module k Q]

theorem literal_desuspension_even_triple31
    (g : J → ℤ) (m : List J → Letters k J)
    (F : Words k J →ₗ[k] Q) (a b c : J)
    (ha : g a = -1) (hb : g b = -1) :
    F (letter (BarDesuspension.twist g m [a,b,c])) =
      -F (letter (m [a,b,c])) := by
  have hp : BarDesuspension.phase g [a,b,c] = (-3 : ℤ) := by
    simp [BarDesuspension.phase, ha, hb]
  have hs : BarCoderivation.koszulSign k (-3) = (-1 : k) := by
    rw [show (-3 : ℤ) = (-1) + 2 * (-1) from by decide,
      BarDesuspension.sign_even, BarDesuspension.sign_neg_one]
  simp only [BarDesuspension.twist, hp, hs, neg_one_smul, map_neg]

#print axioms literal_desuspension_even_triple31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
