import HigherReconstruction.HHBarCharBiFreeEnds
import HigherReconstruction.HHBarCharBiLengthCells

/-! The original fixed-length word slice has free outside letters and
the original fixed-length middle words. The two maps literally split or
concatenate the same words. This is the linear and action carrier,
before the DG differential and K-projectivity comparisons. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k]

abbrev ExactLengthTwoEndedTensor (k A : Type*) [Field k] (n : ℕ) :=
  L k A ⊗[k] (↥(exactLengthWords k A n) ⊗[k] L k A)

def liftMiddleSlice (n : ℕ) : TwoEndedWordTensor k A →ₗ[k] ExactLengthTwoEndedTensor k A n :=
  TensorProduct.map LinearMap.id (TensorProduct.map (lengthRead n) LinearMap.id)

def forgetMiddleSlice (n : ℕ) : ExactLengthTwoEndedTensor k A n →ₗ[k] TwoEndedWordTensor k A :=
  TensorProduct.map LinearMap.id (TensorProduct.map (exactLengthWords k A n).subtype LinearMap.id)

theorem liftMiddleSlice_tmul (n : ℕ) (a : L k A) (w : V k A) (b : L k A) :
    liftMiddleSlice n (a ⊗ₜ[k] (w ⊗ₜ[k] b)) = a ⊗ₜ[k] (lengthRead n w ⊗ₜ[k] b) := by
  simp only [liftMiddleSlice,TensorProduct.map_tmul,LinearMap.id_apply]

theorem forgetMiddleSlice_tmul {n : ℕ} (a : L k A) (w : exactLengthWords k A n) (b : L k A) :
    forgetMiddleSlice n (a ⊗ₜ[k] (w ⊗ₜ[k] b)) = a ⊗ₜ[k] (w.val ⊗ₜ[k] b) := by
  simp only [forgetMiddleSlice,TensorProduct.map_tmul,LinearMap.id_apply,Submodule.subtype_apply]

theorem liftForgetMiddleSlice {n : ℕ} (t : ExactLengthTwoEndedTensor k A n) :
    liftMiddleSlice n (forgetMiddleSlice n t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul w b =>
      have e : lengthRead n w.val = w := Subtype.ext (lengthPick_fixed w.property)
      rw [forgetMiddleSlice_tmul,liftMiddleSlice_tmul,e]

theorem forgetLiftMiddle_onEnds (n : ℕ) {x : V k A} (hx : x ∈ AtLeast k A 2) :
    forgetMiddleSlice n (liftMiddleSlice n (splitTwoEnds x)) =
      splitTwoEnds (lengthPick (n+2) x) := by
  apply on_cells (P := fun x => forgetMiddleSlice n (liftMiddleSlice n (splitTwoEnds x)) =
    splitTwoEnds (lengthPick (n+2) x)) x hx
  · simp only [map_zero]
  · intro u v hu hv
    simp only [map_add,hu,hv]
  · intro r w hw
    simp only [map_smul,hw]
  · intro a w b
    have e : a ⊗ₜ[k] ((lengthRead n w).val ⊗ₜ[k] b) =
        a ⊗ₜ[k] (lengthPick n w ⊗ₜ[k] b) := rfl
    simpa only [splitTwoEnds_cell,liftMiddleSlice_tmul,forgetMiddleSlice_tmul,lengthPick_cell] using e

#print axioms liftForgetMiddleSlice
#print axioms forgetLiftMiddle_onEnds
end HigherReconstruction.Characteristic.DiagonalBar
