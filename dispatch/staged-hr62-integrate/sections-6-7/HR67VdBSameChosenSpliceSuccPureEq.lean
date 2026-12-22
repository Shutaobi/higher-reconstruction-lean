import HigherReconstruction.HR67VdBSameChosenSpliceSuccPureReads
import HigherReconstruction.HR67VdBSameChosenLengthRetag

/-! Lift the one-head pure coefficient equality to the same indexed
carrier, using only the separately controlled successor-length retag.
This compares pure values, not arbitrary maps of iterated tensors. -/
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

local notation "head" => vdBSameChosenHeadPure LX RX LY RY commX commY basis eta
local notation "splice" => vdBSameChosenSplicePure LX RX LY RY commX commY basis eta

theorem vdBSameChosenSpliceSuccPure_eq (n m : ℕ) (v : V) (x : (P n).carrier)
    (y : (P m).carrier) :
    let A := P ((n+1)+m)
    let C := P ((n+m)+1)
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup C.carrier := C.add
    vdBIndexedCarrierRetag P (vdBSpliceSuccLength n m)
        (splice (n+1) m (head n v x) y) =
      head (n+m) v (splice n m x y) := by
  let A := P ((n+1)+m)
  let C := P ((n+m)+1)
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup C.carrier := C.add
  let u : A.carrier := splice (n+1) m (head n v x) y
  let w : C.carrier := head (n+m) v (splice n m x y)
  let h : (n+1)+m = (n+m)+1 := vdBSpliceSuccLength n m
  change vdBIndexedCarrierRetag P h u = w
  apply C.read_injective
  funext p
  obtain ⟨z, rfl⟩ := (originalJunctionEquiv Γv (n+m)).surjective p
  let p := originalJunctionEquiv Γv (n+m) z
  calc
    _ = A.read u (vdBSpliceSuccPathLeft Γv n m p) :=
      vdBIndexedCarrierRetag_read P h u p.val (p.property.trans h.symm)
    _ = _ := vdBSameChosenSpliceSuccPure_read LX RX LY RY commX commY basis eta n m v x y z

#print axioms vdBSameChosenSpliceSuccPure_eq
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
