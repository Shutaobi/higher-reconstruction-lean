import HigherReconstruction.HR67VdBSameChosenLengthSplice
import HigherReconstruction.HR67VdBOriginalNativeLengthProductCut
import HigherReconstruction.GZLiteralFiniteCut

/-! The original finite cut reads the product of two actual
homogeneous layers as the zero-extension of their same chosen
splice. No product on a replacement completion is defined. -/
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

theorem vdBSameChosenSplice_originalReduce_tmul (N n m : ℕ)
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
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
    let u := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m t
    Literal.reduce Γv N (Literal.prod
      (originalLengthZeroExtend Γv n (A.read x)) (originalLengthZeroExtend Γv m (D.read y))) =
    Literal.reduce Γv N (originalLengthZeroExtend Γv (n+m) (C.read u)) := by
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
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n m)
  let u := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n m t
  have heq : originalNativeLengthProduct Γv (A.read x) (D.read y) = C.read u := by
    funext p
    exact (vdBOriginalNativeLengthProduct_read_cut Γv n m (A.read x) (D.read y) p).trans
      (vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n m x y p).symm
  refine congrArg (fun f : (Γv).Path → k => Literal.reduce Γv N f) ?_
  calc
    _ = originalLengthZeroExtend Γv (n+m)
        (originalNativeLengthProduct Γv (A.read x) (D.read y)) :=
      (originalLengthZeroExtend_product Γv (A.read x) (D.read y)).symm
    _ = _ := congrArg (originalLengthZeroExtend Γv (n+m)) heq

theorem vdBSameChosenHomogeneousProduct_originalReduce_off (N n m : ℕ)
    (x : (P n).carrier) (y : (P m).carrier) (h : N < n+m) :
    Literal.reduce Γv N (Literal.prod
      (originalLengthZeroExtend Γv n ((P n).read x))
      (originalLengthZeroExtend Γv m ((P m).read y))) = 0 := by
  funext p
  change Literal.prod (originalLengthZeroExtend Γv n ((P n).read x))
    (originalLengthZeroExtend Γv m ((P m).read y)) p.val = 0
  have hp : p.val.arrows.length ≠ n+m :=
    ne_of_lt (lt_of_le_of_lt p.property h)
  exact originalNativeLengthProduct_zero_off_sum Γv ((P n).read x) ((P m).read y) p.val hp

#print axioms vdBSameChosenSplice_originalReduce_tmul
#print axioms vdBSameChosenHomogeneousProduct_originalReduce_off
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
