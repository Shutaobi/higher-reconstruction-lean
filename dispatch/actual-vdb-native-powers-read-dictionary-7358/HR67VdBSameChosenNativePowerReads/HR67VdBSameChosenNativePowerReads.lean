import HigherReconstruction.HR67VdBSameChosenNativePowers

/-! The same-witness tensor recursion on one actual chosen generator
and one prior tensor-power vector. There is no additional coordinate
agreement hypothesis. -/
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
local notation "F₁" => vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta

theorem vdBSameChosenNativePower_tmul (n : ℕ) (x : V) (y : (P n).carrier)
    (p : OriginalWordJunction Γv n) :
    let A : VdBLeftIndexedLayer (k:=k) Γv n := P n
    letI : Module (I → k) V := vdBActualGeneratorModule RX RY
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.left
    (P (n+1)).read (show V ⊗[I → k] A.carrier from x ⊗ₜ[I → k] y)
        (originalJunctionEquiv Γv n p) =
      F₁ x p.val.1 * (P n).read y p.val.2 := by
  letI : Fintype J := vdBSameChosenLetterFintype B
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  letI : Module (I → k) (J → k) := endpointModule (k:=k) (Γv).dst
  let A : VdBLeftIndexedLayer (k:=k) Γv n := P n
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.left
  change (vdBLeftIndexedSucc Γv Head n A).read
      (show V ⊗[I → k] A.carrier from x ⊗ₜ[I → k] y) (originalJunctionEquiv Γv n p) =
    Head x p.val.1 * A.read y p.val.2
  exact vdBLeftIndexedSucc_tmul Γv Head n A x y p

#print axioms vdBSameChosenNativePower_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
