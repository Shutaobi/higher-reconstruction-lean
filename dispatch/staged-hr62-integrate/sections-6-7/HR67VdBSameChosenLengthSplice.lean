import HigherReconstruction.HR67VdBTransportedLengthSplice
import HigherReconstruction.HR67VdBSameChosenNativePowers

/-! The splice candidate on the originally chosen recursive powers.
Its sole test here reads a pure tensor at the actual split word.
No identification with recursive concatenation is asserted. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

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

def vdBSameChosenLengthSplice (n m : ℕ) :
    let A := P n
    let D := P m
    let C := P (n+m)
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
    (A.carrier ⊗[I → k] D.carrier) →ₗ[I → k] C.carrier :=
  vdBTransportedLengthSplice (P n) (P m) (P (n+m))

theorem vdBSameChosenLengthSplice_tmul_read (n m : ℕ) (x : (P n).carrier)
    (y : (P m).carrier) (p : OriginalLengthWord Γv (n+m)) :
    let A := P n
    let D := P m
    let C := P (n+m)
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
    C.read (vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
        (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] y)) p =
      A.read x (vdBOriginalLengthCutAt Γv n m p).val.1 *
        D.read y (vdBOriginalLengthCutAt Γv n m p).val.2 :=
  vdBTransportedLengthSplice_tmul_read (P n) (P m) (P (n+m)) x y p

#print axioms vdBSameChosenLengthSplice
#print axioms vdBSameChosenLengthSplice_tmul_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
