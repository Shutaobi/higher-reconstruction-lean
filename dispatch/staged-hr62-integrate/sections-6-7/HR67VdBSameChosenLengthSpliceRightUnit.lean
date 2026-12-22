import HigherReconstruction.HR67VdBSameChosenLengthSplice
import HigherReconstruction.HR67VdBSameChosenLengthRetag
import HigherReconstruction.HR67VdBOriginalCutRightUnit

/-! The already defined splice with the actual zero power on its
right equals the original exterior right action on the whole same
chosen layer. The pure input is typed before installing the output's
different cut-middle action, even if the carriers are definitionally
the same at n+0. -/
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

theorem vdBSameChosenLengthSplice_zeroRight_action (n : ℕ) (x : (P n).carrier)
    (s : (P 0).carrier) :
    let S := P 0
    let A := P n
    let C := P (n+0)
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup C.carrier := C.add
    letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) S.carrier := S.left
    let t := (show A.carrier ⊗[I → k] S.carrier from x ⊗ₜ[I → k] s)
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n 0)
    vdBIndexedCarrierRetag P (Nat.add_zero n)
        (vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n 0 t) =
      A.rightAct s x := by
  let S := P 0
  let A := P n
  let C := P (n+0)
  letI : AddCommGroup S.carrier := S.add
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup C.carrier := C.add
  letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) S.carrier := S.left
  let t := (show A.carrier ⊗[I → k] S.carrier from x ⊗ₜ[I → k] s)
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n 0)
  let u := vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n 0 t
  change vdBIndexedCarrierRetag P (Nat.add_zero n) u = A.rightAct s x
  apply A.read_injective
  funext p
  let p₀ := vdBOriginalZeroSuffix Γv p
  have hprod : C.read u p₀ = originalNativeLengthProduct Γv (A.read x) (S.read s) p₀ :=
    (vdBSameChosenLengthSplice_tmul_read LX RX LY RY commX commY basis eta n 0 x s p₀).trans
      (vdBOriginalNativeLengthProduct_read_cut Γv n 0 (A.read x) (S.read s) p₀).symm
  calc
    _ = C.read u p₀ := vdBIndexedCarrierRetag_read P (Nat.add_zero n) u p.val p₀.property
    _ = originalNativeLengthProduct Γv (A.read x) (S.read s) p₀ := hprod
    _ = A.read x p * s (originalWordFinish Γv n p) := vdBOriginalZeroSuffix_product Γv s (A.read x) p
    _ = s (originalWordFinish Γv n p) * A.read x p := mul_comm _ _
    _ = _ := (A.read_rightAct s x p).symm

theorem vdBSameChosenLengthSplice_zeroRight_one (n : ℕ) (x : (P n).carrier) :
    let S := P 0
    let s : S.carrier := (1 : I → k)
    let A := P n
    let C := P (n+0)
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup C.carrier := C.add
    letI : AddCommMonoid S.carrier := S.add.toAddCommMonoid
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) S.carrier := S.left
    let t := (show A.carrier ⊗[I → k] S.carrier from x ⊗ₜ[I → k] s)
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle Γv n 0)
    vdBIndexedCarrierRetag P (Nat.add_zero n)
        (vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta n 0 t) =
      x := by
  have h : (P n).rightAct (1 : I → k) x = x := by
    letI : AddCommGroup (P n).carrier := (P n).add
    letI : Module (I → k) (P n).carrier := (P n).right
    exact one_smul (I → k) x
  exact (vdBSameChosenLengthSplice_zeroRight_action LX RX LY RY commX commY basis eta n x (1 : I → k)).trans h

#print axioms vdBSameChosenLengthSplice_zeroRight_action
#print axioms vdBSameChosenLengthSplice_zeroRight_one
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
