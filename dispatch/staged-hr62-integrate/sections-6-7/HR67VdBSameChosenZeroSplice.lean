import HigherReconstruction.HR67VdBIndexedLayerZeroSplice
import HigherReconstruction.HR67VdBSameChosenNativePowers

/-! Same-witness specialization of the two transported zero
multiplications. The scalar is literally from P₀ of the chosen
basis and eta, and the result is in the actual Pₙ, not an array. -/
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

theorem vdBSameChosenNativePower_zeroSplice_actions (n : ℕ) (s : (P 0).carrier)
    (x : (P n).carrier) :
    let A := P n
    letI : AddCommGroup A.carrier := A.add
    (A.readAddEquiv).symm (fun p => originalNativeLengthProduct Γv
      ((P 0).read s) (A.read x) (vdBOriginalZeroPrefix Γv p)) = A.leftAct s x ∧
    (A.readAddEquiv).symm (fun p => originalNativeLengthProduct Γv
      (A.read x) ((P 0).read s) (vdBOriginalZeroSuffix Γv p)) = A.rightAct s x :=
  ⟨(P n).zeroSpliceLeft_eq s x, (P n).zeroSpliceRight_eq s x⟩

theorem vdBSameChosenNativePower_zeroSplice_one (n : ℕ) (x : (P n).carrier) :
    (P n).zeroSpliceLeft (show (P 0).carrier from (1 : I → k)) x = x ∧
    (P n).zeroSpliceRight (show (P 0).carrier from (1 : I → k)) x = x :=
  (P n).zeroSplice_one x

#print axioms vdBSameChosenNativePower_zeroSplice_actions
#print axioms vdBSameChosenNativePower_zeroSplice_one
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
