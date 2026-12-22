import HigherReconstruction.HR67VdBSameChosenLengthSplice

/-! Right-exterior action on one pure tensor of the same actual
splice. Read the scalar at the terminal label of the same suffix.
The two path factors keep their order; only the ground-field scalar
is placed on the right in the right-action coefficient read. -/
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

theorem vdBSameChosenLengthSplice_rightAct_tmul (n m : ℕ) (s : I → k)
    (x : (P n).carrier) (y : (P m).carrier) :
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
    let t := (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] y)
    let t' := (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] (D.rightAct s y))
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
    let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
    C.rightAct s (μ t) = μ t' := by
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
  let t := (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] y)
  let t' := (show A.carrier ⊗[I → k] D.carrier from x ⊗ₜ[I → k] (D.rightAct s y))
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
  let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
  change C.rightAct s (μ t) = μ t'
  apply C.read_injective
  funext p
  let c := vdBOriginalLengthCutAt Γv n m p
  have hf : originalWordFinish Γv m c.val.2 = originalWordFinish Γv (n+m) p :=
    (originalLengthWordAppend_finish Γv c.val.1 c.val.2 c.property).symm.trans
      (congrArg (originalWordFinish Γv (n+m)) (vdBOriginalLengthCutAt_reappend Γv n m p))
  have hx : C.read (μ t) p = A.read x c.val.1 * D.read y c.val.2 :=
    vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n m x y p
  have hy : C.read (μ t') p = A.read x c.val.1 * D.read (D.rightAct s y) c.val.2 :=
    vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n m x (D.rightAct s y) p
  have hout : C.read (C.rightAct s (μ t)) p = C.read (μ t) p * s (originalWordFinish Γv (n+m) p) :=
    (C.read_rightAct s (μ t) p).trans (mul_comm _ _)
  have hright : D.read (D.rightAct s y) c.val.2 = D.read y c.val.2 * s (originalWordFinish Γv m c.val.2) :=
    (D.read_rightAct s y c.val.2).trans (mul_comm _ _)
  calc
    _ = C.read (μ t) p * s (originalWordFinish Γv (n+m) p) := hout
    _ = (A.read x c.val.1 * D.read y c.val.2) * s (originalWordFinish Γv m c.val.2) := by
      rw [hx, hf]
    _ = A.read x c.val.1 * (D.read y c.val.2 * s (originalWordFinish Γv m c.val.2)) := mul_assoc _ _ _
    _ = A.read x c.val.1 * D.read (D.rightAct s y) c.val.2 :=
      congrArg (fun z : k => A.read x c.val.1 * z) hright.symm
    _ = _ := hy.symm

#print axioms vdBSameChosenLengthSplice_rightAct_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
