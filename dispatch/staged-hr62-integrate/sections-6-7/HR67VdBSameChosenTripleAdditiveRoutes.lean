import HigherReconstruction.HR67VdBSameChosenLengthSplice
import HigherReconstruction.HR67VdBSameChosenLengthRetag
import HigherReconstruction.HR67VdBTransportedLengthSpliceExteriorLinear
import HigherReconstruction.HR67VdBOriginalIndexedTripleAssociator

/-! The two actual additive routes from the same left-associated
triple tensor of the selected powers. The inner maps are only
exterior-linear retypings of the original splice; the outer maps
are the original chosen splice itself. -/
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

local notation "J" => Letter I (VdBChosenArrowIndex B)
local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta
local notation "μ" => vdBSameChosenLengthSplice LX RX LY RY commX commY basis eta

def vdBSameChosenTripleLeftAdd (n m r : ℕ) :
    letI : Fintype J := vdBSameChosenLetterFintype B
    let W := P (n+(m+r))
    letI : AddCommGroup W.carrier := W.add
    VdBOriginalIndexedTripleLeftTensor (P n) (P m) (P r) →+ W.carrier := by
  letI : Fintype J := vdBSameChosenLetterFintype B
  let A := P n
  let D := P m
  let E := P r
  let S := P (n+m)
  let U := P ((n+m)+r)
  let W := P (n+(m+r))
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : AddCommGroup S.carrier := S.add
  letI : AddCommGroup U.carrier := U.add
  letI : AddCommGroup W.carrier := W.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) E.carrier := E.left
  letI : Module (I → k) S.carrier := S.right
  let Q := A.carrier ⊗[I → k] D.carrier
  letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
  letI : Module (I → k) U.carrier :=
    vdBIndexedLayerCoordModule U (vdBOriginalLengthCutMiddle Γv (n+m) r)
  let inner : Q →ₗ[I → k] S.carrier := vdBTransportedLengthSpliceRightLinear A D S
  let id : E.carrier →ₗ[I → k] E.carrier := LinearMap.id
  let outer : (S.carrier ⊗[I → k] E.carrier) →ₗ[I → k] U.carrier := μ (n+m) r
  let f := outer.comp (TensorProduct.map inner id)
  exact (vdBIndexedCarrierRetag P (Nat.add_assoc n m r)).toAddMonoidHom.comp f.toAddMonoidHom

def vdBSameChosenTripleRightAdd (n m r : ℕ) :
    letI : Fintype J := vdBSameChosenLetterFintype B
    let W := P (n+(m+r))
    letI : AddCommGroup W.carrier := W.add
    VdBOriginalIndexedTripleLeftTensor (P n) (P m) (P r) →+ W.carrier := by
  letI : Fintype J := vdBSameChosenLetterFintype B
  let A := P n
  let D := P m
  let E := P r
  let S := P (m+r)
  let W := P (n+(m+r))
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : AddCommGroup S.carrier := S.add
  letI : AddCommGroup W.carrier := W.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.right
  letI : Module (I → k) E.carrier := E.left
  letI : Module (I → k) S.carrier := S.left
  let Q := D.carrier ⊗[I → k] E.carrier
  letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule D E
  letI : Module (I → k) W.carrier :=
    vdBIndexedLayerCoordModule W (vdBOriginalLengthCutMiddle Γv n (m+r))
  let inner : Q →ₗ[I → k] S.carrier := vdBTransportedLengthSpliceLeftLinear D E S
  let id : A.carrier →ₗ[I → k] A.carrier := LinearMap.id
  let outer : (A.carrier ⊗[I → k] S.carrier) →ₗ[I → k] W.carrier := μ n (m+r)
  let a := vdBOriginalIndexedTripleAssociator A D E
  let g := outer.comp (TensorProduct.map id inner)
  exact g.toAddMonoidHom.comp a.toAddMonoidHom

#print axioms vdBSameChosenTripleLeftAdd
#print axioms vdBSameChosenTripleRightAdd
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
