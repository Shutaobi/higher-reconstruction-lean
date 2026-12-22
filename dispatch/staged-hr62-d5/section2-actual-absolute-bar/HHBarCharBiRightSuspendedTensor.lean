import HigherReconstruction.HHBarCharBiFreeLengthSlice

/-! The actual free length-slice carrier with the right outside letter
read in unsuspended coordinates. This is the same native ring action,
via the original involution on the right letter, not an alternate bar. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] (g : A → ℤ)

def rightThetaTensor (n : ℕ) : Module.End k (ExactLengthTwoEndedTensor k A n) :=
  TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (θ g 1))

theorem rightThetaTensor_tmul (n : ℕ) (a : L k A) (w : exactLengthWords k A n) (c : L k A) :
    rightThetaTensor g n (a ⊗ₜ[k] (w ⊗ₜ[k] c)) = a ⊗ₜ[k] (w ⊗ₜ[k] (θ g 1 c)) := by
  simp only [rightThetaTensor,TensorProduct.map_tmul,LinearMap.id_apply]

theorem rightThetaTensor_involutive {n : ℕ} (t : ExactLengthTwoEndedTensor k A n) :
    rightThetaTensor g n (rightThetaTensor g n t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul w b => rw [rightThetaTensor_tmul,rightThetaTensor_tmul,theta_twice]

def rightThetaTensorEquiv (n : ℕ) : ExactLengthTwoEndedTensor k A n ≃ₗ[k] ExactLengthTwoEndedTensor k A n where
  toFun := rightThetaTensor g n
  invFun := rightThetaTensor g n
  left_inv := rightThetaTensor_involutive g
  right_inv := rightThetaTensor_involutive g
  map_add' _ _ := map_add (rightThetaTensor g n) _ _
  map_smul' _ _ := map_smul (rightThetaTensor g n) _ _

def actualTopFreeEquiv (n : ℕ) : ExactLengthTwoEndedTensor k A n ≃ₗ[k] ↥(exactLengthWords k A (n+2)) :=
  (rightThetaTensorEquiv g n).trans (actualTwoEndedLengthTensorEquiv n)

theorem actualTopFreeEquiv_tmul (n : ℕ) (a : L k A) (w : exactLengthWords k A n) (c : L k A) :
    (actualTopFreeEquiv g n (a ⊗ₜ[k] (w ⊗ₜ[k] c))).val = letter a * w.val * letter (θ g 1 c) := by
  change (actualJoinLengthTensor n (rightThetaTensor g n (a ⊗ₜ[k] (w ⊗ₜ[k] c)))).val = _
  rw [rightThetaTensor_tmul,actualJoinLengthTensor_tmul]

theorem actualTopFreeEquiv_left (D : RawDG k g) (n : ℕ)
    (u a c : L k A) (w : exactLengthWords k A n) :
    left D u (actualTopFreeEquiv g n (a ⊗ₜ[k] (w ⊗ₜ[k] c))).val =
      (actualTopFreeEquiv g n (D.mul u a ⊗ₜ[k] (w ⊗ₜ[k] c))).val := by
  simpa only [actualTopFreeEquiv_tmul,joinTwoEnds_cell] using
    joinTwoEnds_left D u a w.val (θ g 1 c)

theorem actualTopFreeEquiv_right (D : RawDG k g) (n : ℕ)
    (u a c : L k A) (w : exactLengthWords k A n) :
    right D (θ g 1 u) (actualTopFreeEquiv g n (a ⊗ₜ[k] (w ⊗ₜ[k] c))).val =
      (actualTopFreeEquiv g n (a ⊗ₜ[k] (w ⊗ₜ[k] D.mul c u))).val := by
  simp only [actualTopFreeEquiv_tmul,right_apply,theta_mul]

#print axioms rightThetaTensor_involutive
#print axioms actualTopFreeEquiv
#print axioms actualTopFreeEquiv_tmul
#print axioms actualTopFreeEquiv_left
#print axioms actualTopFreeEquiv_right
end HigherReconstruction.Characteristic.DiagonalBar
