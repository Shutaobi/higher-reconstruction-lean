import HigherReconstruction.HR67VdBSameChosenNativePowerReads

/-! The genuine first generator in the selected recursive powers is
the existing pure head with the actual zero-word unit in its tail.
Its coordinate and both labels are those of the original first
letter, not an additional choice of generator frame. -/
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

theorem vdBSameChosenGenerator_unitTail_read (v : V) (p : OriginalLengthWord Γv 1) :
    let A := P 0
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.left
    letI : Module (I → k) V := vdBActualGeneratorModule RX RY
    let u : A.carrier := (1 : I → k)
    let t := (show V ⊗[I → k] A.carrier from v ⊗ₜ[I → k] u)
    let j := (originalJunctionEquiv Γv 0).symm p
    (P 1).read t p = H v j.val.1 ∧
      p.val.start = (Γv).src j.val.1 ∧
      originalWordFinish Γv 1 p = (Γv).dst j.val.1 := by
  let A := P 0
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  let u : A.carrier := (1 : I → k)
  let t : V ⊗[I → k] A.carrier := v ⊗ₜ[I → k] u
  let e := originalJunctionEquiv Γv 0
  let j := e.symm p
  have hp : e j = p := e.apply_symm_apply p
  have hu : A.read u j.val.2 = 1 := by
    change A.read u j.val.2 = (1 : I → k) (originalWordStart Γv 0 j.val.2)
    exact vdBSameChosenNativePower_zero LX RX LY RY commX commY basis eta (1 : I → k) j.val.2
  change (P 1).read t p = H v j.val.1 ∧
    p.val.start = (Γv).src j.val.1 ∧
    originalWordFinish Γv 1 p = (Γv).dst j.val.1
  constructor
  · calc
      _ = (P 1).read t (e j) := congrArg ((P 1).read t) hp.symm
      _ = H v j.val.1 * A.read u j.val.2 :=
        vdBSameChosenNativePower_tmul LX RX LY RY commX commY basis eta 0 v u j
      _ = _ := by rw [hu, mul_one]
  · constructor
    · calc
        _ = (e j).val.start := (congrArg (fun w : OriginalLengthWord Γv 1 => w.val.start) hp).symm
        _ = _ := (originalJunctionEquiv_reads Γv 0 j).1
    · calc
        _ = originalWordFinish Γv 1 (e j) := (congrArg (originalWordFinish Γv 1) hp).symm
        _ = originalWordFinish Γv 0 j.val.2 := (originalJunctionEquiv_reads Γv 0 j).2.2
        _ = originalWordStart Γv 0 j.val.2 := vdBOriginalLengthZero_finishes Γv j.val.2
        _ = _ := j.property.symm

#print axioms vdBSameChosenGenerator_unitTail_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
