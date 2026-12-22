import HigherReconstruction.HHBarCharBiRightSuspendedTensor
import HigherReconstruction.HHBarCharBiTopCellDifferential
import HigherReconstruction.HHBarCharBiTopSliceDifferential
import HigherReconstruction.HHBarCharBiMiddleDifferential

/-! The genuine free-slot transport of the differential on the actual
length-slice quotient. The original signed differential agrees with the
two outside differentials and the fixed-length middle differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

def actualMiddleParity (g : A → ℤ) (n : ℕ) : Module.End k ↥(exactLengthWords k A n) :=
  (lengthRead n).comp ((parity g).comp (exactLengthWords k A n).subtype)

def actualTensorD (n : ℕ) : Module.End k (ExactLengthTwoEndedTensor k A n) :=
  TensorProduct.map D.d (TensorProduct.map LinearMap.id LinearMap.id) +
  TensorProduct.map (θ g 1) (TensorProduct.map (actualMiddleD D n) LinearMap.id) +
  TensorProduct.map (θ g 1) (TensorProduct.map (actualMiddleParity g n) D.d)

theorem actualTensorD_tmul (n : ℕ) (a c : L k A) (w : exactLengthWords k A n) :
    actualTensorD D n (a ⊗ₜ[k] (w ⊗ₜ[k] c)) =
      D.d a ⊗ₜ[k] (w ⊗ₜ[k] c) +
      θ g 1 a ⊗ₜ[k] (actualMiddleD D n w ⊗ₜ[k] c) +
      θ g 1 a ⊗ₜ[k] (actualMiddleParity g n w ⊗ₜ[k] D.d c) := by
  simp only [actualTensorD,LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.id_apply]

theorem actualTopFreeEquiv_cellD (n : ℕ) (a c : L k A) (w : exactLengthWords k A n) :
    actualTopLengthD D n (actualTopFreeEquiv g n (a ⊗ₜ[k] (w ⊗ₜ[k] c))) =
      actualTopFreeEquiv g n (actualTensorD D n (a ⊗ₜ[k] (w ⊗ₜ[k] c))) := by
  rw [actualTensorD_tmul,map_add,map_add]
  apply Subtype.ext
  change (actualTopLengthD D n (actualTopFreeEquiv g n (a ⊗ₜ[k] (w ⊗ₜ[k] c)))).val =
    (actualTopFreeEquiv g n (D.d a ⊗ₜ[k] (w ⊗ₜ[k] c))).val +
    (actualTopFreeEquiv g n (θ g 1 a ⊗ₜ[k] (actualMiddleD D n w ⊗ₜ[k] c))).val +
    (actualTopFreeEquiv g n (θ g 1 a ⊗ₜ[k] (actualMiddleParity g n w ⊗ₜ[k] D.d c))).val
  simp only [actualTopLengthD_val,actualTopFreeEquiv_tmul]
  have hw : w.val ∈ upperWords k A n :=
    supported_imp (P := fun w : List A => w.length=n) w.property (fun _ h => le_of_eq h)
  simpa only [lengthPick_fixed w.property] using lengthPick_bd_cell_top D n a c hw

theorem actualTopFreeEquiv_mapD (n : ℕ) (t : ExactLengthTwoEndedTensor k A n) :
    actualTopLengthD D n (actualTopFreeEquiv g n t) = actualTopFreeEquiv g n (actualTensorD D n t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul w c => exact actualTopFreeEquiv_cellD D n a c w

theorem actualTensorD_sq (n : ℕ) (t : ExactLengthTwoEndedTensor k A n) :
    actualTensorD D n (actualTensorD D n t) = 0 := by
  apply (actualTopFreeEquiv g n).injective
  rw [← actualTopFreeEquiv_mapD,← actualTopFreeEquiv_mapD,actualTopLengthD_sq,map_zero]

#print axioms actualTensorD_tmul
#print axioms actualTopFreeEquiv_mapD
#print axioms actualTensorD_sq
end HigherReconstruction.Characteristic.DiagonalBar
