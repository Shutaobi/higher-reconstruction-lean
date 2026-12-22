import HigherReconstruction.FixedPhi

/-! Transport equal actual cyclic lines at one fixed underlying map,
without reducing either of the coefficient charts. -/
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

theorem literal_fixed_image_of_line_equalities31 {U V : Type*}
    (F : U → V) {C C' : Set U} {D D' : Set V}
    (hc : C = C') (hd : D = D') :
    (F '' C' = D') ↔ (F '' C = D) := by
  rw [hc, hd]

#print axioms literal_fixed_image_of_line_equalities31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
