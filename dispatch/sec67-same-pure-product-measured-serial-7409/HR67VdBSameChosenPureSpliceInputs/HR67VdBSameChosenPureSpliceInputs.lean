import HigherReconstruction.HR67VdBSameChosenNativePowerReads
import HigherReconstruction.HR67VdBSameChosenLengthSplice

/-! Two genuine pure inputs with their actual module dictionaries.
The head input is the existing recursive pure tensor. The splice
input is the previously defined splice applied to the pure tensor
of the same chosen powers, not a new multiplication. -/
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

local notation "V" => VdBActualGeneratorSpace k I X Y
local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta
local notation "H" => vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta

def vdBSameChosenHeadPure (n : ℕ) (v : V) (x : (P n).carrier) : (P (n+1)).carrier := by
  let A := P n
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  exact (show V ⊗[I → k] A.carrier from v ⊗ₜ[I → k] x)

theorem vdBSameChosenHeadPure_read (n : ℕ) (v : V) (x : (P n).carrier)
    (p : OriginalWordJunction Γv n) :
    (P (n+1)).read (vdBSameChosenHeadPure LX RX LY RY commX commY basis eta n v x)
        (originalJunctionEquiv Γv n p) =
      H v p.val.1 * (P n).read x p.val.2 :=
  vdBSameChosenNativePower_tmul LX RX LY RY commX commY basis eta n v x p

def vdBSameChosenSplicePure (n m : ℕ) (x : (P n).carrier) (y : (P m).carrier) :
    (P (n+m)).carrier := by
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
  exact vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
    (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] y)

theorem vdBSameChosenSplicePure_read (n m : ℕ) (x : (P n).carrier) (y : (P m).carrier)
    (p : OriginalLengthWord Γv (n+m)) :
    (P (n+m)).read (vdBSameChosenSplicePure LX RX LY RY commX commY basis eta n m x y) p =
      (P n).read x (vdBOriginalLengthCutAt Γv n m p).val.1 *
        (P m).read y (vdBOriginalLengthCutAt Γv n m p).val.2 :=
  vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n m x y p

#print axioms vdBSameChosenHeadPure_read
#print axioms vdBSameChosenSplicePure_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
