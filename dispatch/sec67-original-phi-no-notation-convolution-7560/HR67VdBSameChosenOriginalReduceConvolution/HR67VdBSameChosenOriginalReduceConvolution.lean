import HigherReconstruction.HR67VdBSameChosenLengthConvolutionRead
import HigherReconstruction.HR67VdBSameChosenOriginalFiniteSupport

/-! The arbitrary-family coefficient comparison on each old inclusive
Literal.reduce cut, both through the same Φ and as a finite sum of
the same chosen homogeneous products. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped BigOperators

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
local notation "Family" => ((n : ℕ) → (P n).carrier)
local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta
local notation "conv" => vdBSameChosenLengthConvolution LX RX LY RY commX commY basis eta

theorem vdBSameChosenSplice_originalReduce_convolution (N : ℕ) (x y : Family) :
    Literal.reduce Γv N (Literal.prod (Φ x) (Φ y)) =
      Literal.reduce Γv N (Φ (conv x y)) := by
  funext p
  exact vdBSameChosenPhi_convolution_coeff LX RX LY RY commX commY basis eta x y p.val

theorem vdBSameChosenSplice_originalReduce_convolution_finite (N : ℕ) (x y : Family) :
    Literal.reduce Γv N (Literal.prod (Φ x) (Φ y)) =
      Literal.reduce Γv N
        (∑ n ∈ Finset.range (N+1),
          originalLengthZeroExtend Γv n ((P n).read (conv x y n))) := by
  funext p
  calc
    _ = Φ (conv x y) p.val :=
      vdBSameChosenPhi_convolution_coeff LX RX LY RY commX commY basis eta x y p.val
    _ = _ := (vdBSameChosenFiniteSupport_originalReduce LX RX LY RY commX commY basis eta
      N (conv x y) p).symm

#print axioms vdBSameChosenSplice_originalReduce_convolution
#print axioms vdBSameChosenSplice_originalReduce_convolution_finite
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
