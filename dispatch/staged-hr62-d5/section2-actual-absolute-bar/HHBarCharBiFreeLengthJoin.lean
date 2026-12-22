import HigherReconstruction.HHBarCharBiFreeLengthMaps

/-! Two audited endpoints of the actual fixed-length word equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k]

theorem joinForget_fixed_tmul {n : ℕ} (a : L k A) (w : exactLengthWords k A n) (b : L k A) :
    lengthPick (n+2) (joinTwoEnds (forgetMiddleSlice n (a ⊗ₜ[k] (w ⊗ₜ[k] b)))) =
      joinTwoEnds (forgetMiddleSlice n (a ⊗ₜ[k] (w ⊗ₜ[k] b))) := by
  simp only [forgetMiddleSlice_tmul,joinTwoEnds_cell,lengthPick_cell,lengthPick_fixed w.property]

theorem joinForget_fixed {n : ℕ} (t : ExactLengthTwoEndedTensor k A n) :
    lengthPick (n+2) (joinTwoEnds (forgetMiddleSlice n t)) =
      joinTwoEnds (forgetMiddleSlice n t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul w b => exact joinForget_fixed_tmul a w b

def actualJoinLengthTensor (n : ℕ) :
    ExactLengthTwoEndedTensor k A n →ₗ[k] ↥(exactLengthWords k A (n+2)) :=
  LinearMap.codRestrict _ (joinTwoEnds.comp (forgetMiddleSlice n)) fun t =>
    joinForget_fixed t ▸ lengthPick_supported (n+2) (joinTwoEnds (forgetMiddleSlice n t))

theorem actualJoinLengthTensor_tmul {n : ℕ} (a : L k A) (w : exactLengthWords k A n) (b : L k A) :
    (actualJoinLengthTensor n (a ⊗ₜ[k] (w ⊗ₜ[k] b))).val = letter a * w.val * letter b := by
  change joinTwoEnds (forgetMiddleSlice n (a ⊗ₜ[k] (w ⊗ₜ[k] b))) = _
  rw [forgetMiddleSlice_tmul,joinTwoEnds_cell]

#print axioms joinForget_fixed_tmul
#print axioms joinForget_fixed
#print axioms actualJoinLengthTensor_tmul
end HigherReconstruction.Characteristic.DiagonalBar
