import HigherReconstruction.HR67VdBSameChosenPhiGenerator
import HigherReconstruction.HR67VdBOriginalCompletedTimeBlock

/-! The unchanged time block of the chosen length-product chart.
The ordinary and opposite corners of the original vector are zero;
the actual corner equivalence leaves its time coefficient untouched.
No differential or change of normalization is asserted here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical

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
local notation "H" => vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta
local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta

local notation "gen" => vdBSameChosenCompletedGenerator LX RX LY RY commX commY basis eta

theorem vdBSameChosenLengthPhi_timeBlock (s : I → k) :
    Φ (gen ((0 : X), ((0 : Y), s))) =
      vdBOriginalCompletedTimeMap (vdBChosenQuiver B) s := by
  let C := vdBActualGeneratorCornerEquiv LX RX LY RY commX commY
  let z : X × (Y × (I → k)) := (0, (0, s))
  have hz : C z = (0, (0, s)) := by
    apply Prod.ext
    · change vdBChosenCornerDecomp LX RX commX (0 : X) = 0
      exact map_zero (vdBChosenCornerDecomp LX RX commX)
    · apply Prod.ext
      · change ((vdBChosenCornerDecomp LY RY commY).trans
          (vdBActualReverseFrameFlip LY RY)) (0 : Y) = 0
        exact map_zero ((vdBChosenCornerDecomp LY RY commY).trans
          (vdBActualReverseFrameFlip LY RY))
      · rfl
  calc
    _ = vdBNativeOneLetterInsert Γv (H z) :=
      vdBSameChosenLengthPhi_generator LX RX LY RY commX commY basis eta z
    _ = vdBChosenNativeGeneratorMap basis eta (0, (0, s)) := by
      change vdBChosenNativeGeneratorMap basis eta (C z) = _
      rw [hz]
    _ = _ := vdBChosenNativeTimeBlock_read basis eta s

#print axioms vdBSameChosenLengthPhi_timeBlock
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
