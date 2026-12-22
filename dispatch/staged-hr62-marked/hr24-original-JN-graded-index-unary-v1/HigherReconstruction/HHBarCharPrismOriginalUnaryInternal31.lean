import HigherReconstruction.HHBarCharPairCycle

/-! The original singleton internal face, with both old endpoint labels.
This reads only the unary internal terms, not the Hochschild endpoint terms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

theorem originalPrism_inside_singleton31 (W : Odd D) (s : Bool) (F : Family k A)
    (i j : Bool) (a : L k A) :
    inside W s j (ev F j) [(a, i)] =
      -ev F j [((if s then W.shear j i a else D.d a), i)] := by
  cases s <;> simp [inside]

theorem originalPrism_shifted_singleton31 (W : Odd D) (p : ℤ) (F : Family k A)
    (i j : Bool) (a : L k A) :
    shifted W p F j [(a, i)] =
      W.shear j i (ev F j [(a, i)]) +
        koszulSign k (p + 1) • ev F j [(W.shear j i a, i)] := by
  rw [shifted, originalPrism_inside_singleton31 W true F i j a]
  simp [stop, smul_neg, sub_neg_eq_add]

#print axioms originalPrism_inside_singleton31
#print axioms originalPrism_shifted_singleton31
end HigherReconstruction.Characteristic.DiagonalBar.Prism
