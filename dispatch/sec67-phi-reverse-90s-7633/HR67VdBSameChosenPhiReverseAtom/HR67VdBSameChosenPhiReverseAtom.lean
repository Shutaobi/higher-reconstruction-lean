import HigherReconstruction.HR67VdBSameChosenPhiGenerator
import HigherReconstruction.HR67VdBChosenGeneratorLiteralAtoms

/-! The exact source argument of VdB (10.9) in the previously chosen
length product. It is the actual opposite η-dual corner translated
by the verified first-letter read, not an arbitrary lift of a path.
The first equality is about the input of the differential, not its output. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical TensorProduct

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

local notation "V" => VdBActualGeneratorSpace k I X Y
local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta
local notation "H" => vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta
local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta

local notation "gen" => vdBSameChosenCompletedGenerator LX RX LY RY commX commY basis eta

def vdBSameChosenCompletedReverse (i j : I) (a : B i j) :
    (n : ℕ) → (P n).carrier :=
  gen ((vdBActualGeneratorCornerEquiv LX RX LY RY commX commY).symm
    (vdBChosenReverseGeneratorBlock basis eta i j a))

theorem vdBSameChosenLengthPhi_reverse_atom (i j : I) (a : B i j) :
    Φ (vdBSameChosenCompletedReverse LX RX LY RY commX commY basis eta i j a) =
      Literal.atom (q:=Γv) j [PCDual.GZ.reverse ⟨i,j,a⟩] := by
  let C := vdBActualGeneratorCornerEquiv LX RX LY RY commX commY
  let z := vdBChosenReverseGeneratorBlock basis eta i j a
  calc
    _ = vdBNativeOneLetterInsert Γv (H (C.symm z)) :=
      vdBSameChosenLengthPhi_generator LX RX LY RY commX commY basis eta (C.symm z)
    _ = vdBChosenNativeGeneratorMap basis eta z := by
      change vdBChosenNativeGeneratorMap basis eta (C (C.symm z)) = _
      rw [C.apply_symm_apply]
    _ = _ := vdBChosenNativeReverseGenerator_atom basis eta i j a

#print axioms vdBSameChosenCompletedReverse
#print axioms vdBSameChosenLengthPhi_reverse_atom
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
