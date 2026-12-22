import HigherReconstruction.HR67VdBSameChosenLengthSpliceOuterRight
import HigherReconstruction.HR67VdBIndexedLayerRightOnStoredLeft
import HigherReconstruction.HR67VdBIndexedLayerRightSpliceFrame

/-! The same chosen splice commutes with the actual right exterior
action as a linear-map equality on the existing balanced tensor.
The input endomorphism is typed in the stored left module; the
output endomorphism is typed in the cut-middle module. -/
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

theorem vdBSameChosenLengthSplice_outerRight (n m : ℕ) (s : I → k) :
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
    let e : Module.End (I → k) A.carrier := LinearMap.id
    let F : Module.End (I → k) D.carrier := vdBIndexedLayerRightOnStoredLeft D s
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
    let G : Module.End (I → k) C.carrier :=
      vdBIndexedLayerRightSpliceFrame C (vdBOriginalLengthCutMiddle Γv n m) s
    let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
    G.comp μ = μ.comp (TensorProduct.map e F) := by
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
  let e : Module.End (I → k) A.carrier := LinearMap.id
  let F : Module.End (I → k) D.carrier := vdBIndexedLayerRightOnStoredLeft D s
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
  let G : Module.End (I → k) C.carrier :=
    vdBIndexedLayerRightSpliceFrame C (vdBOriginalLengthCutMiddle Γv n m) s
  let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
  change G.comp μ = μ.comp (TensorProduct.map e F)
  apply TensorProduct.ext'
  intro x y
  let t : A.carrier ⊗[I → k] D.carrier := x ⊗ₜ[I → k] y
  let t' : A.carrier ⊗[I → k] D.carrier := x ⊗ₜ[I → k] (D.rightAct s y)
  have he : e x = x := rfl
  have hF : F y = D.rightAct s y := vdBIndexedLayerRightOnStoredLeft_apply D s y
  have ht : TensorProduct.map e F t = t' := by
    calc
      _ = (e x) ⊗ₜ[I → k] (F y) := TensorProduct.map_tmul e F x y
      _ = x ⊗ₜ[I → k] (F y) :=
        congrArg (fun z : A.carrier => (z ⊗ₜ[I → k] (F y) : A.carrier ⊗[I → k] D.carrier)) he
      _ = _ :=
        congrArg (fun z : D.carrier => (x ⊗ₜ[I → k] z : A.carrier ⊗[I → k] D.carrier)) hF
  change G (μ t) = μ (TensorProduct.map e F t)
  calc
    _ = C.rightAct s (μ t) :=
      vdBIndexedLayerRightSpliceFrame_apply C (vdBOriginalLengthCutMiddle Γv n m) s (μ t)
    _ = μ t' := vdBSameChosenLengthSplice_rightAct_tmul LX RX LY RY commX commY basis eta n m s x y
    _ = _ := congrArg (fun z : A.carrier ⊗[I → k] D.carrier => μ z) ht.symm

#print axioms vdBSameChosenLengthSplice_outerRight
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
