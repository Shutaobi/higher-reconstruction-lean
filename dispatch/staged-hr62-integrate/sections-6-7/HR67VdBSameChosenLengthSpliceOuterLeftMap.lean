import HigherReconstruction.HR67VdBSameChosenLengthSpliceOuterLeft
import HigherReconstruction.HR67VdBIndexedLayerLeftSpliceFrame

/-! The left exterior action commutes with the same splice as an
equality of linear maps on the actual balanced tensor. The frame is
the existing left action typed in the middle module, not a new
operation on the chosen powers. -/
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

theorem vdBSameChosenLengthSplice_outerLeft (n m : ℕ) (s : I → k) :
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
    let F : Module.End (I → k) A.carrier :=
      vdBIndexedLayerLeftSpliceFrame A (originalWordFinish Γv n) s
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
    let G : Module.End (I → k) C.carrier :=
      vdBIndexedLayerLeftSpliceFrame C (vdBOriginalLengthCutMiddle Γv n m) s
    let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
    G.comp μ = μ.comp (TensorProduct.map F (LinearMap.id : D.carrier →ₗ[I → k] D.carrier)) := by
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
  let F : Module.End (I → k) A.carrier :=
    vdBIndexedLayerLeftSpliceFrame A (originalWordFinish Γv n) s
  let e : D.carrier →ₗ[I → k] D.carrier := LinearMap.id
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
  let G : Module.End (I → k) C.carrier :=
    vdBIndexedLayerLeftSpliceFrame C (vdBOriginalLengthCutMiddle Γv n m) s
  let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
  change G.comp μ = μ.comp (TensorProduct.map F e)
  apply TensorProduct.ext'
  intro x y
  let t : A.carrier ⊗[I → k] D.carrier := x ⊗ₜ[I → k] y
  let t' : A.carrier ⊗[I → k] D.carrier := A.leftAct s x ⊗ₜ[I → k] y
  have hF : F x = A.leftAct s x :=
    vdBIndexedLayerLeftSpliceFrame_apply A (originalWordFinish Γv n) s x
  have ht : TensorProduct.map F e t = t' := by
    have hmap := TensorProduct.map_tmul F e x y
    change TensorProduct.map F e t = _
    exact hmap.trans (congrArg (fun z : A.carrier => (z ⊗ₜ[I → k] y :
      A.carrier ⊗[I → k] D.carrier)) hF)
  change G (μ t) = μ (TensorProduct.map F e t)
  calc
    _ = C.leftAct s (μ t) :=
      vdBIndexedLayerLeftSpliceFrame_apply C (vdBOriginalLengthCutMiddle Γv n m) s (μ t)
    _ = μ t' := vdBSameChosenLengthSplice_leftAct_tmul LX RX LY RY commX commY basis eta n m s x y
    _ = _ := congrArg (fun z : A.carrier ⊗[I → k] D.carrier => μ z) ht.symm

#print axioms vdBSameChosenLengthSplice_outerLeft
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
