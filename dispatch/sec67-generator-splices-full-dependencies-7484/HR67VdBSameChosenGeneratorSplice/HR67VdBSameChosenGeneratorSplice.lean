import HigherReconstruction.HR67VdBSameChosenGeneratorUnitTail
import HigherReconstruction.HR67VdBSameChosenLengthSplice
import HigherReconstruction.HR67VdBSameChosenLengthRetag
import HigherReconstruction.HR67VdBOriginalLengthCutOne

/-! The actual splice of the existing length-one generator
with an arbitrary vector of the same chosen tail power is the original
recursive pure tensor. Only the length index 1+n is retagged. -/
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

theorem vdBSameChosenGeneratorSplice_isHead (n : ℕ) (v : V) (x : (P n).carrier) :
    let S := P 0
    let A := P 1
    let D := P n
    let C := P (1+n)
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
    letI : Module (I → k) S.carrier := S.left
    letI : Module (I → k) V := vdBActualGeneratorModule RX RY
    let s₀ : S.carrier := (1 : I → k)
    let g : A.carrier := (show V ⊗[I → k] S.carrier from v ⊗ₜ[I → k] s₀)
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
    letI : Module (I → k) D.carrier := D.left
    let w : (P (n+1)).carrier := (show V ⊗[I → k] D.carrier from v ⊗ₜ[I → k] x)
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    let t := (show A.carrier ⊗[I → k] D.carrier from g ⊗ₜ[I → k] x)
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C
      (vdBOriginalLengthCutMiddle Γv 1 n)
    vdBIndexedCarrierRetag P (Nat.add_comm 1 n)
        (vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta 1 n t) = w := by
  let S := P 0
  let A := P 1
  let D := P n
  let C := P (1+n)
  letI : AddCommGroup S.carrier := S.add
  letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
  letI : Module (I → k) S.carrier := S.left
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  let s₀ : S.carrier := (1 : I → k)
  let g : A.carrier := (show V ⊗[I → k] S.carrier from v ⊗ₜ[I → k] s₀)
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
  letI : Module (I → k) D.carrier := D.left
  let w : (P (n+1)).carrier := (show V ⊗[I → k] D.carrier from v ⊗ₜ[I → k] x)
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.right
  let t := (show A.carrier ⊗[I → k] D.carrier from g ⊗ₜ[I → k] x)
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C
    (vdBOriginalLengthCutMiddle Γv 1 n)
  let y : C.carrier := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta 1 n t
  change vdBIndexedCarrierRetag P (Nat.add_comm 1 n) y = w
  apply (P (n+1)).read_injective
  funext p
  obtain ⟨z, rfl⟩ := (originalJunctionEquiv Γv n).surjective p
  let p := originalJunctionEquiv Γv n z
  let pL := vdBOriginalLengthCutOnePath Γv n p
  let c := vdBOriginalLengthCutAt Γv 1 n pL
  let j := (originalJunctionEquiv Γv 0).symm c.val.1
  have hc : j.val.1 = z.val.1 ∧ c.val.2 = z.val.2 :=
    vdBOriginalLengthCutOne_matches Γv n z
  have hg : A.read g c.val.1 = H v j.val.1 :=
    (vdBSameChosenGenerator_unitTail_read LX RX LY RY commX commY basis eta v c.val.1).1
  calc
    _ = C.read y pL := vdBIndexedCarrierRetag_read P (Nat.add_comm 1 n) y p.val pL.property
    _ = A.read g c.val.1 * D.read x c.val.2 :=
      vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta 1 n g x pL
    _ = H v z.val.1 * D.read x z.val.2 := by rw [hg, hc.1, hc.2]
    _ = _ := (vdBSameChosenNativePower_tmul LX RX LY RY commX commY basis eta n v x z).symm

#print axioms vdBSameChosenGeneratorSplice_isHead
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
