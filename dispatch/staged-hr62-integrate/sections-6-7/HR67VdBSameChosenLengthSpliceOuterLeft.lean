import HigherReconstruction.HR67VdBSameChosenLengthSplice

/-! The actual left exterior action of the same selected splice on
a pure tensor. The left action is evaluated through the start
of the exact prefix, while the input tensor remains right/left
balanced. No right-exterior or global claim is made. -/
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

theorem vdBSameChosenLengthSplice_leftAct_tmul (n m : ℕ) (s : I → k)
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
    let t' := (show A.carrier ⊗[I → k] D.carrier from A.leftAct s x ⊗ₜ[I → k] y)
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
    let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
    C.leftAct s (μ t) = μ t' := by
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
  let t' := (show A.carrier ⊗[I → k] D.carrier from A.leftAct s x ⊗ₜ[I → k] y)
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
  let μ := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m
  change C.leftAct s (μ t) = μ t'
  apply C.read_injective
  funext p
  let c := vdBOriginalLengthCutAt Γv n m p
  have hs : originalWordStart Γv n c.val.1 = originalWordStart Γv (n+m) p :=
    (vdBOriginalLengthCutAt_read Γv n m p).1
  have hx : C.read (μ t) p = A.read x c.val.1 * D.read y c.val.2 :=
    vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n m x y p
  have hleft : C.read (μ t') p = A.read (A.leftAct s x) c.val.1 * D.read y c.val.2 :=
    vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n m (A.leftAct s x) y p
  calc
    _ = s (originalWordStart Γv (n+m) p) * C.read (μ t) p := C.read_leftAct s (μ t) p
    _ = s (originalWordStart Γv n c.val.1) * (A.read x c.val.1 * D.read y c.val.2) := by
      rw [hx, hs]
    _ = (s (originalWordStart Γv n c.val.1) * A.read x c.val.1) * D.read y c.val.2 :=
      (mul_assoc _ _ _).symm
    _ = A.read (A.leftAct s x) c.val.1 * D.read y c.val.2 :=
      congrArg (fun z : k => z * D.read y c.val.2) (A.read_leftAct s x c.val.1).symm
    _ = _ := hleft.symm

#print axioms vdBSameChosenLengthSplice_leftAct_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
