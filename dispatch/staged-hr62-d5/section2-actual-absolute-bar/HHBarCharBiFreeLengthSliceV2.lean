import HigherReconstruction.HHBarCharBiFreeLengthMaps

/-! The fixed-length original word slice and its actual free outside
letters. The previous module supplies the exact support projection
commuting with the real endpoint split. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k]

private theorem exactLength_long {n : ℕ} {x : V k A}
    (hx : x ∈ exactLengthWords k A (n+2)) : x ∈ AtLeast k A 2 :=
  supported_imp (P := fun w => w.length=n+2) hx (by intro w hw; omega)

theorem joinForget_fixed {n : ℕ} (t : ExactLengthTwoEndedTensor k A n) :
    lengthPick (n+2) (joinTwoEnds (forgetMiddleSlice n t)) =
      joinTwoEnds (forgetMiddleSlice n t) := by
  let u := joinTwoEnds (forgetMiddleSlice n t)
  have hu : u ∈ AtLeast k A 2 := joinTwoEnds_long _
  have hp : lengthPick (n+2) u ∈ AtLeast k A 2 := exactLength_long (lengthPick_supported _ _)
  have e : splitTwoEnds (lengthPick (n+2) u) = splitTwoEnds u := calc
    _ = forgetMiddleSlice n (liftMiddleSlice n (splitTwoEnds u)) :=
      (forgetLiftMiddle_onEnds n hu).symm
    _ = forgetMiddleSlice n t :=
      congrArg (forgetMiddleSlice n)
        ((congrArg (liftMiddleSlice n) (splitTwoEnds_join (forgetMiddleSlice n t))).trans
          (liftForgetMiddleSlice t))
    _ = _ := (splitTwoEnds_join (forgetMiddleSlice n t)).symm
  have h := congrArg joinTwoEnds e
  rw [joinTwoEnds_split hp,joinTwoEnds_split hu] at h
  exact h

def actualJoinLengthTensor (n : ℕ) :
    ExactLengthTwoEndedTensor k A n →ₗ[k] ↥(exactLengthWords k A (n+2)) :=
  LinearMap.codRestrict _ (joinTwoEnds.comp (forgetMiddleSlice n)) fun t =>
    joinForget_fixed t ▸ lengthPick_supported (n+2) (joinTwoEnds (forgetMiddleSlice n t))

def actualSplitLengthTensor (n : ℕ) :
    ↥(exactLengthWords k A (n+2)) →ₗ[k] ExactLengthTwoEndedTensor k A n :=
  (liftMiddleSlice n).comp (splitTwoEnds.comp (exactLengthWords k A (n+2)).subtype)

def actualTwoEndedLengthTensorEquiv (n : ℕ) :
    ExactLengthTwoEndedTensor k A n ≃ₗ[k] ↥(exactLengthWords k A (n+2)) where
  toFun := actualJoinLengthTensor n
  invFun := actualSplitLengthTensor n
  left_inv t := by
    change liftMiddleSlice n (splitTwoEnds (joinTwoEnds (forgetMiddleSlice n t))) = t
    rw [splitTwoEnds_join,liftForgetMiddleSlice]
  right_inv z := by
    apply Subtype.ext
    change joinTwoEnds (forgetMiddleSlice n (liftMiddleSlice n (splitTwoEnds z.val))) = z.val
    have hz := exactLength_long z.property
    rw [forgetLiftMiddle_onEnds n hz,lengthPick_fixed z.property,joinTwoEnds_split hz]
  map_add' _ _ := map_add (actualJoinLengthTensor n) _ _
  map_smul' _ _ := map_smul (actualJoinLengthTensor n) _ _

theorem actualJoinLengthTensor_tmul {n : ℕ} (a : L k A) (w : exactLengthWords k A n) (b : L k A) :
    (actualJoinLengthTensor n (a ⊗ₜ[k] (w ⊗ₜ[k] b))).val = letter a * w.val * letter b := by
  change joinTwoEnds (forgetMiddleSlice n (a ⊗ₜ[k] (w ⊗ₜ[k] b))) = _
  rw [forgetMiddleSlice_tmul,joinTwoEnds_cell]

#print axioms joinForget_fixed
#print axioms actualTwoEndedLengthTensorEquiv
#print axioms actualJoinLengthTensor_tmul
end HigherReconstruction.Characteristic.DiagonalBar
