import HigherReconstruction.HHBarCharBiFreeLengthJoin

/-! Two audited endpoints of the actual fixed-length word equivalence. -/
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

def actualSplitLengthTensor (n : ℕ) :
    ↥(exactLengthWords k A (n+2)) →ₗ[k] ExactLengthTwoEndedTensor k A n :=
  (liftMiddleSlice n).comp (splitTwoEnds.comp (exactLengthWords k A (n+2)).subtype)

theorem actualSplitJoinLengthTensor {n : ℕ} (t : ExactLengthTwoEndedTensor k A n) :
    actualSplitLengthTensor n (actualJoinLengthTensor n t) = t := by
  change liftMiddleSlice n (splitTwoEnds (joinTwoEnds (forgetMiddleSlice n t))) = t
  rw [splitTwoEnds_join,liftForgetMiddleSlice]

theorem actualJoinSplitLengthTensor {n : ℕ} (z : exactLengthWords k A (n+2)) :
    actualJoinLengthTensor n (actualSplitLengthTensor n z) = z := by
  apply Subtype.ext
  change joinTwoEnds (forgetMiddleSlice n (liftMiddleSlice n (splitTwoEnds z.val))) = z.val
  have hz := exactLength_long z.property
  have h := congrArg joinTwoEnds (forgetLiftMiddle_onEnds n hz)
  have hf := congrArg (fun y : V k A => joinTwoEnds (splitTwoEnds y)) (lengthPick_fixed z.property)
  exact h.trans (hf.trans (joinTwoEnds_split hz))

def actualTwoEndedLengthTensorEquiv (n : ℕ) :
    ExactLengthTwoEndedTensor k A n ≃ₗ[k] ↥(exactLengthWords k A (n+2)) where
  toFun := actualJoinLengthTensor n
  invFun := actualSplitLengthTensor n
  left_inv := actualSplitJoinLengthTensor
  right_inv := actualJoinSplitLengthTensor
  map_add' _ _ := map_add (actualJoinLengthTensor n) _ _
  map_smul' _ _ := map_smul (actualJoinLengthTensor n) _ _

#print axioms actualSplitJoinLengthTensor
#print axioms actualJoinSplitLengthTensor
#print axioms actualTwoEndedLengthTensorEquiv
end HigherReconstruction.Characteristic.DiagonalBar
