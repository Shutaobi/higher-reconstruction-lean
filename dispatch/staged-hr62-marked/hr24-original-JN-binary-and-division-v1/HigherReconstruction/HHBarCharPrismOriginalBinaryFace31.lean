import HigherReconstruction.HHBarCharPairCycle

/-! The literal adjacent-product face of the original two-arrow splice:
i −b→ j −a→ l. The deformation coefficient has no composition face. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

theorem originalPrism_inside_pair_constant31 (W : Odd D) (F : Family k A)
    (i j l : Bool) (a b : L k A) :
    inside W false l (ev F l) [(a, j), (b, i)] =
      -ev F l [(D.d a, j), (b, i)] +
        ev F l [(D.mul (parityX g a) b, i)] -
        ev F l [(parityX g a, j), (D.d b, i)] := by
  simp [inside, sub_eq_add_neg]

theorem originalPrism_inside_pair_deformation31 (W : Odd D) (F : Family k A)
    (i j l : Bool) (a b : L k A) :
    inside W true l (ev F l) [(a, j), (b, i)] =
      -ev F l [(W.shear l j a, j), (b, i)] -
        ev F l [(parityX g a, j), (W.shear j i b, i)] := by
  simp [inside, sub_eq_add_neg]

#print axioms originalPrism_inside_pair_constant31
#print axioms originalPrism_inside_pair_deformation31
end HigherReconstruction.Characteristic.DiagonalBar.Prism
