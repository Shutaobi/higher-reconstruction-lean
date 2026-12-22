import HigherReconstruction.HR67VdBSameChosenLengthSpliceOuterRightMap

/-! At the second junction of the actual triple cut, the coefficient
of the same splice is balanced on the full first tensor, not just on
a pure representative of it. This is the relation for forming the
left-associated triple tensor, not an associator or a new product. -/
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

theorem vdBSameChosenTripleRightCut_balance (n m r : ℕ)
    (p : OriginalLengthWord Γv ((n+m)+r)) (s : I → k) (z : (P r).carrier) :
    let A := P n
    let D := P m
    let C := P (n+m)
    let E := P r
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    let e : Module.End (I → k) A.carrier := LinearMap.id
    let F : Module.End (I → k) D.carrier := vdBIndexedLayerRightOnStoredLeft D s
    let T := TensorProduct.map e F
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C
      (vdBOriginalLengthCutMiddle Γv n m)
    let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
    let c := vdBOriginalLengthCutAt Γv (n+m) r p
    ∀ w : A.carrier ⊗[I → k] D.carrier,
      C.read (μ (T w)) c.val.1 * E.read z c.val.2 =
        C.read (μ w) c.val.1 * E.read (E.leftAct s z) c.val.2 := by
  let A := P n
  let D := P m
  let C := P (n+m)
  let E := P r
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup C.carrier := C.add
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  let e : Module.End (I → k) A.carrier := LinearMap.id
  let F : Module.End (I → k) D.carrier := vdBIndexedLayerRightOnStoredLeft D s
  let T := TensorProduct.map e F
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C
    (vdBOriginalLengthCutMiddle Γv n m)
  let G : Module.End (I → k) C.carrier :=
    vdBIndexedLayerRightSpliceFrame C (vdBOriginalLengthCutMiddle Γv n m) s
  let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
  let c := vdBOriginalLengthCutAt Γv (n+m) r p
  change ∀ w : A.carrier ⊗[I → k] D.carrier,
    C.read (μ (T w)) c.val.1 * E.read z c.val.2 =
      C.read (μ w) c.val.1 * E.read (E.leftAct s z) c.val.2
  intro w
  have hMap : G.comp μ = μ.comp T :=
    vdBSameChosenLengthSplice_outerRight LX RX LY RY commX commY basis eta n m s
  have hw : G (μ w) = μ (T w) :=
    congrArg (fun f : (A.carrier ⊗[I → k] D.carrier) →ₗ[I → k] C.carrier => f w) hMap
  have ha : μ (T w) = C.rightAct s (μ w) :=
    hw.symm.trans
      (vdBIndexedLayerRightSpliceFrame_apply C (vdBOriginalLengthCutMiddle Γv n m) s (μ w))
  have hcut : originalWordFinish Γv (n+m) c.val.1 =
      originalWordStart Γv r c.val.2 := c.property
  calc
    _ = (s (originalWordFinish Γv (n+m) c.val.1) * C.read (μ w) c.val.1) *
        E.read z c.val.2 := by rw [ha, C.read_rightAct]
    _ = s (originalWordFinish Γv (n+m) c.val.1) *
        (C.read (μ w) c.val.1 * E.read z c.val.2) := mul_assoc _ _ _
    _ = C.read (μ w) c.val.1 *
        (s (originalWordStart Γv r c.val.2) * E.read z c.val.2) := by
      rw [hcut]
      exact mul_left_comm _ _ _
    _ = _ := congrArg (fun a : k => C.read (μ w) c.val.1 * a) (E.read_leftAct s z c.val.2).symm

#print axioms vdBSameChosenTripleRightCut_balance
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
