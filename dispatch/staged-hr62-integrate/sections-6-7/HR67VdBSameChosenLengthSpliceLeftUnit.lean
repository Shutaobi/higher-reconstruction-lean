import HigherReconstruction.HR67VdBSameChosenLengthSplice
import HigherReconstruction.HR67VdBSameChosenLengthRetag
import HigherReconstruction.HR67VdBOriginalCutZeroAssoc

/-! The already defined splice with the actual zero power on its
left equals the original exterior left action on the whole same
chosen layer, after the one length-zero retag. -/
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

theorem vdBSameChosenLengthSplice_zeroLeft_action (n : ℕ) (s : (P 0).carrier)
    (x : (P n).carrier) :
    let S := P 0
    let A := P n
    let C := P (0+n)
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup C.carrier := C.add
    letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) S.carrier := S.right
    letI : Module (I → k) A.carrier := A.left
    let t := (show S.carrier ⊗[I → k] A.carrier from s ⊗ₜ[I → k] x)
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv 0 n)
    vdBIndexedCarrierRetag P (Nat.zero_add n)
        (vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta 0 n t) =
      A.leftAct s x := by
  let S := P 0
  let A := P n
  let C := P (0+n)
  letI : AddCommGroup S.carrier := S.add
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup C.carrier := C.add
  letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) S.carrier := S.right
  letI : Module (I → k) A.carrier := A.left
  let t := (show S.carrier ⊗[I → k] A.carrier from s ⊗ₜ[I → k] x)
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv 0 n)
  let u := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta 0 n t
  change vdBIndexedCarrierRetag P (Nat.zero_add n) u = A.leftAct s x
  apply A.read_injective
  funext p
  let p₀ := vdBOriginalZeroPrefix Γv p
  have hprod : C.read u p₀ = originalNativeLengthProduct Γv (S.read s) (A.read x) p₀ :=
    (vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta 0 n s x p₀).trans
      (vdBOriginalNativeLengthProduct_read_cut Γv 0 n (S.read s) (A.read x) p₀).symm
  calc
    _ = C.read u p₀ := vdBIndexedCarrierRetag_read P (Nat.zero_add n) u p.val p₀.property
    _ = originalNativeLengthProduct Γv (S.read s) (A.read x) p₀ := hprod
    _ = s (originalWordStart Γv n p) * A.read x p := vdBOriginalZeroPrefix_product Γv s (A.read x) p
    _ = _ := (A.read_leftAct s x p).symm

theorem vdBSameChosenLengthSplice_zeroLeft_one (n : ℕ) (x : (P n).carrier) :
    let S := P 0
    let s : S.carrier := (1 : I → k)
    let A := P n
    let C := P (0+n)
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup C.carrier := C.add
    letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) S.carrier := S.right
    letI : Module (I → k) A.carrier := A.left
    let t := (show S.carrier ⊗[I → k] A.carrier from s ⊗ₜ[I → k] x)
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv 0 n)
    vdBIndexedCarrierRetag P (Nat.zero_add n)
        (vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta 0 n t) =
      x := by
  have h : (P n).leftAct (1 : I → k) x = x := by
    letI : AddCommGroup (P n).carrier := (P n).add
    letI : Module (I → k) (P n).carrier := (P n).left
    exact one_smul (I → k) x
  exact (vdBSameChosenLengthSplice_zeroLeft_action LX RX LY RY commX commY basis eta n (1 : I → k) x).trans h

#print axioms vdBSameChosenLengthSplice_zeroLeft_action
#print axioms vdBSameChosenLengthSplice_zeroLeft_one
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
