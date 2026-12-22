import HigherReconstruction.HR67VdBSameChosenTripleAdditiveRoutes
import HigherReconstruction.HR67VdBOriginalIndexedTripleAssociatorPure
import HigherReconstruction.HR67VdBSameChosenSplicePureAssoc

/-! The actual additive routes agree on a left nested pure tensor.
This is the comparison on the exact original µ and exact α; extension
to all tensors is intentionally a separate step. -/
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
local notation "splice" => vdBSameChosenSplicePure LX RX LY RY commX commY basis eta
local notation "leftRoute" => vdBSameChosenTripleLeftAdd LX RX LY RY commX commY basis eta
local notation "rightRoute" => vdBSameChosenTripleRightAdd LX RX LY RY commX commY basis eta

theorem vdBSameChosenTripleAdditiveRoutes_pure (n m r : ℕ) (x : (P n).carrier)
    (y : (P m).carrier) (z : (P r).carrier) :
    letI : Fintype J := vdBSameChosenLetterFintype B
    let t := vdBOriginalIndexedTripleLeftPure (P n) (P m) (P r) x y z
    leftRoute n m r t = rightRoute n m r t := by
  letI : Fintype J := vdBSameChosenLetterFintype B
  let A := P n
  let D := P m
  let E := P r
  let U := P ((n+m)+r)
  let W := P (n+(m+r))
  letI : AddCommGroup U.carrier := U.add
  letI : AddCommGroup W.carrier := W.add
  let t := vdBOriginalIndexedTripleLeftPure A D E x y z
  let F := leftRoute n m r
  let G := rightRoute n m r
  let retag := vdBIndexedCarrierRetag P (Nat.add_assoc n m r)
  let L : U.carrier := splice (n+m) r (splice n m x y) z
  let R : W.carrier := splice n (m+r) x (splice m r y z)
  have hL : F t = retag L := by
    let S := P (n+m)
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup E.carrier := E.add
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
    letI : AddCommMonoid E.carrier := E.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) E.carrier := E.left
    let Q := A.carrier ⊗[I → k] D.carrier
    let u : Q := x ⊗ₜ[I → k] y
    letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
    letI : Module (I → k) S.carrier := S.right
    letI : Module (I → k) U.carrier :=
      vdBIndexedLayerCoordModule U (vdBOriginalLengthCutMiddle Γv (n+m) r)
    let inner : Q →ₗ[I → k] S.carrier := vdBTransportedLengthSpliceRightLinear A D S
    let id : E.carrier →ₗ[I → k] E.carrier := LinearMap.id
    let outer : (S.carrier ⊗[I → k] E.carrier) →ₗ[I → k] U.carrier := μ (n+m) r
    have hInner : inner u = splice n m x y :=
      congrArg (fun f : Q →+ S.carrier => f u)
        (vdBTransportedLengthSplice_exterior_toAddMonoidHom A D S).2
    change retag (outer (TensorProduct.map inner id (u ⊗ₜ[I → k] z))) = retag L
    calc
      _ = retag (outer (inner u ⊗ₜ[I → k] id z)) :=
        congrArg (fun w => retag (outer w)) (TensorProduct.map_tmul inner id u z)
      _ = _ := congrArg (fun w : S.carrier => retag (outer (w ⊗ₜ[I → k] z))) hInner
  have hR : G t = R := by
    let S := P (m+r)
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup E.carrier := E.add
    letI : AddCommGroup S.carrier := S.add
    letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
    letI : AddCommMonoid D.carrier := D.add.toAddCommMonoid
    letI : AddCommMonoid E.carrier := E.add.toAddCommMonoid
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.right
    letI : Module (I → k) E.carrier := E.left
    let Q := D.carrier ⊗[I → k] E.carrier
    let v : Q := y ⊗ₜ[I → k] z
    letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule D E
    letI : Module (I → k) S.carrier := S.left
    letI : Module (I → k) W.carrier :=
      vdBIndexedLayerCoordModule W (vdBOriginalLengthCutMiddle Γv n (m+r))
    let a := vdBOriginalIndexedTripleAssociator A D E
    let u := vdBOriginalIndexedTripleRightPure A D E x y z
    let id : A.carrier →ₗ[I → k] A.carrier := LinearMap.id
    let inner : Q →ₗ[I → k] S.carrier := vdBTransportedLengthSpliceLeftLinear D E S
    let outer : (A.carrier ⊗[I → k] S.carrier) →ₗ[I → k] W.carrier := μ n (m+r)
    let f := TensorProduct.map id inner
    have hInner : inner v = splice m r y z :=
      congrArg (fun g : Q →+ S.carrier => g v)
        (vdBTransportedLengthSplice_exterior_toAddMonoidHom D E S).1
    have ha : a t = u := vdBOriginalIndexedTripleAssociator_tmul A D E x y z
    change outer (f (a t)) = R
    calc
      _ = outer (f u) := congrArg (fun w => outer (f w)) ha
      _ = outer (id x ⊗ₜ[I → k] inner v) :=
        congrArg outer (TensorProduct.map_tmul id inner x v)
      _ = _ := congrArg (fun w : S.carrier => outer (x ⊗ₜ[I → k] w)) hInner
  change F t = G t
  exact hL.trans ((vdBSameChosenSplicePure_assoc LX RX LY RY commX commY basis eta n m r x y z).trans hR.symm)

#print axioms vdBSameChosenTripleAdditiveRoutes_pure
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
