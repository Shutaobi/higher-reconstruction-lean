import HigherReconstruction.HR67VdBSameChosenLengthConvolutionRead
import HigherReconstruction.HR67GZOriginalFullPathAugmentationIdeal

/-! The original full-path augmentation of the same chosen length
coordinate map reads precisely its zero layer. This uses the literal
empty path at the original vertex, without any product comparison. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I X Y : Type u} [Field k] [Fintype I]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {B : I → I → Type u} [∀ i j, Finite (B i j)]
  (LX RX : (I → k) →ₐ[k] Module.End k X) (LY RY : (I → k) →ₐ[k] Module.End k Y)
  (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))
  (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
  (eta : ∀ i j, VdBActualReverseCorners LY RY i j ≃ₗ[k]
    (VdBActualForwardCorners LX RX i j →ₗ[k] k))

local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta
local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta

theorem vdBSameChosenLengthPhi_originalFullPathAugmentRead
    (x : (n : ℕ) → (P n).carrier) (i : I) :
    originalFullPathAugmentRead Γv (Φ x) i = (show I → k from x 0) i := by
  let p : OriginalLengthWord Γv 0 := ⟨Literal.originalNativeEmptyPath Γv i, rfl⟩
  calc
    _ = Φ x p.val := originalFullPathAugmentRead_eval Γv (Φ x) i
    _ = originalLengthCoordinates (k:=k) Γv (Φ x) 0 p := rfl
    _ = (P 0).read (x 0) p := congrFun
      (vdBSameChosenLengthPhi_coordinates LX RX LY RY commX commY basis eta x 0) p
    _ = _ := vdBSameChosenNativePower_zero LX RX LY RY commX commY basis eta
      (show I → k from x 0) p

#print axioms vdBSameChosenLengthPhi_originalFullPathAugmentRead
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
