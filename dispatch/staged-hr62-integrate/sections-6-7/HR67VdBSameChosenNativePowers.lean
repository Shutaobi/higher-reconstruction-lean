import HigherReconstruction.HR67VdBActualGeneratorBalanced
import HigherReconstruction.HR67VdBLeftIndexedPowers
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! The indexed tensor recursion is performed on the same chosen
VdB forward and opposite generator spaces and their actual time
vector. The first coordinate map is determined by that one basis
and the same eta, not supplied a second time. -/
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
local notation "J" => Letter I (VdBChosenArrowIndex B)
local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "Head" => vdBActualGeneratorFirstLetterRightEquiv LX RX LY RY commX commY basis eta

def vdBSameChosenLetterFintype (B : I → I → Type u) [∀ i j, Finite (B i j)] :
    Fintype (Letter I (VdBChosenArrowIndex B)) := by
  letI : ∀ i j, Fintype (B i j) := fun i j => Fintype.ofFinite (B i j)
  letI : ∀ i, Fintype (Σ j, B i j) := fun _ => inferInstance
  letI : Fintype (VdBChosenArrowIndex B) := inferInstanceAs (Fintype (Σ i, Σ j, B i j))
  infer_instance

def vdBSameChosenNativePower (n : ℕ) : VdBLeftIndexedLayer (k:=k) Γv n := by
  letI : Fintype J := vdBSameChosenLetterFintype B
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  letI : Module (I → k) (J → k) := endpointModule (k:=k) (Γv).dst
  exact vdBLeftIndexedPowers Γv Head n

local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta

theorem vdBSameChosenNativePower_zero (s : I → k) (p : OriginalLengthWord Γv 0) :
    (P 0).read s p = s (originalWordStart Γv 0 p) := rfl

#print axioms vdBSameChosenLetterFintype
#print axioms vdBSameChosenNativePower
#print axioms vdBSameChosenNativePower_zero
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
