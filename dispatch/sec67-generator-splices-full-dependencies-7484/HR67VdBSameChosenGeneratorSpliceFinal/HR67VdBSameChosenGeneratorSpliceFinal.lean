import HigherReconstruction.HR67VdBSameChosenGeneratorUnitTail
import HigherReconstruction.HR67VdBSameChosenLengthSplice
import HigherReconstruction.HR67VdBOriginalLengthCutLast

/-! In the same selected powers the right argument v⊗1 of the
existing splice contributes its frozen generator coefficient at the
literal last letter. The ordered prefix comes from the same input
word and no right-recursive tensor convention is introduced. -/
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

theorem vdBSameChosenGeneratorSplice_final_read (n : ℕ) (x : (P n).carrier)
    (v : V) (p : OriginalLengthWord Γv (n+1)) :
    let S := P 0
    let A := P n
    let D := P 1
    let C := P (n+1)
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
    letI : Module (I → k) S.carrier := S.left
    letI : Module (I → k) V := vdBActualGeneratorModule RX RY
    let s₀ : S.carrier := (1 : I → k)
    let g : D.carrier := (show V ⊗[I → k] S.carrier from v ⊗ₜ[I → k] s₀)
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
    letI : Module (I → k) D.carrier := D.left
    let t := (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] g)
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C
      (vdBOriginalLengthCutMiddle Γv n 1)
    let c := vdBOriginalLengthCutAt Γv n 1 p
    let j := (originalJunctionEquiv Γv 0).symm c.val.2
    C.read (vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n 1 t) p =
        A.read x c.val.1 * H v j.val.1 ∧
      p.val.start = c.val.1.val.start ∧
      p.val.arrows = c.val.1.val.arrows ++ [j.val.1] ∧
      originalWordFinish Γv n c.val.1 = (Γv).src j.val.1 ∧
      originalWordFinish Γv (n+1) p = (Γv).dst j.val.1 := by
  let S := P 0
  let A := P n
  let D := P 1
  let C := P (n+1)
  letI : AddCommGroup S.carrier := S.add
  letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
  letI : Module (I → k) S.carrier := S.left
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  let s₀ : S.carrier := (1 : I → k)
  let g : D.carrier := (show V ⊗[I → k] S.carrier from v ⊗ₜ[I → k] s₀)
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.right
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
  letI : Module (I → k) D.carrier := D.left
  let t := (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] g)
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C
    (vdBOriginalLengthCutMiddle Γv n 1)
  let c := vdBOriginalLengthCutAt Γv n 1 p
  let j := (originalJunctionEquiv Γv 0).symm c.val.2
  have hg : D.read g c.val.2 = H v j.val.1 :=
    (vdBSameChosenGenerator_unitTail_read LX RX LY RY commX commY basis eta v c.val.2).1
  refine ⟨?_, vdBOriginalLengthCutLast_reads Γv n p⟩
  calc
    _ = A.read x c.val.1 * D.read g c.val.2 :=
      vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n 1 x g p
    _ = _ := congrArg (fun a : k => A.read x c.val.1 * a) hg

#print axioms vdBSameChosenGeneratorSplice_final_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
