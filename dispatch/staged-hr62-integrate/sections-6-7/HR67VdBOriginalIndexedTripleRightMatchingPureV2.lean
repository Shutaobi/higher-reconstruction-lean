import HigherReconstruction.HR67VdBOriginalIndexedTripleMatchingEquiv

/-! The actual right-associated tensor's matching equivalence reads
a nested pure tensor on the same three original ordered words.
The second balancing uses the pulled initial label of the inner
pair. No associator is used in this read. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
  {q : GradedQuiver I J} {n m r : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n)
  (D : VdBLeftIndexedLayer (k:=k) q m)
  (E : VdBLeftIndexedLayer (k:=k) q r)

local notation "Q" => D.carrier ⊗[I → k] E.carrier
local notation "M" => VdBOriginalLengthJunction q m r
local notation "JR" => VdBOriginalTripleJunctionRight q n m r
local notation "FM" => originalWordFinish q m
local notation "SR" => originalWordStart q r
local notation "FN" => originalWordFinish q n
local notation "SDE" => (fun p : M => originalWordStart q m (Prod.fst (Subtype.val p)))
local notation "MR" => matchingEndpointLabel FN SDE

theorem vdBOriginalIndexedTripleRightMatchingEquiv_nested_tmul
    (x : A.carrier) (y : D.carrier) (z : E.carrier) (p : JR) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup E.carrier := E.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.right
    letI : Module (I → k) E.carrier := E.left
    let t : Q := y ⊗ₜ[I → k] z
    letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule D E
    letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
    vdBOriginalIndexedTripleRightMatchingEquiv A D E
        (show A.carrier ⊗[I → k] Q from x ⊗ₜ[I → k] t) p =
      A.read x p.val.1 * (D.read y p.val.2.val.1 * E.read z p.val.2.val.2) := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.right
  letI : Module (I → k) E.carrier := E.left
  let t : Q := y ⊗ₜ[I → k] z
  letI : Module (I → k) (OriginalLengthWord q m → k) := endpointModule (k:=k) FM
  letI : Module (I → k) (OriginalLengthWord q r → k) := endpointModule (k:=k) SR
  letI : Module (I → k) (M → k) := endpointModule (k:=k) (matchingEndpointLabel FM SR)
  let eD : D.carrier ≃ₗ[I → k] (OriginalLengthWord q m → k) := vdBIndexedLayerCoordEquiv D FM
  let T : Q ≃ₗ[I → k] (M → k) := vdBOriginalIndexedPairMatchingEquiv D E
  let TAdd : Q ≃+ (M → k) := T.toAddEquiv
  let f := TensorProduct.map eD.toLinearMap E.coords.toLinearMap
  let read := matchingEndpointTensorRead (k:=k) FM SR
  have hT : T.toLinearMap = read.comp f := vdBOriginalIndexedPairMatchingEquiv_toLinearMap D E
  have hp : TAdd t p.val.2 = D.read y p.val.2.val.1 * E.read z p.val.2.val.2 := by
    calc
      _ = read (f t) p.val.2 :=
        congrArg (fun g : Q →ₗ[I → k] (M → k) => g t p.val.2) hT
      _ = read (eD y ⊗ₜ[I → k] E.coords z) p.val.2 :=
        congrArg (fun w => read w p.val.2) (TensorProduct.map_tmul eD.toLinearMap E.coords.toLinearMap y z)
      _ = _ := matchingEndpointTensorRead_tmul FM SR (eD y) (E.coords z) p.val.2
  letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule D E
  letI : Module (I → k) (M → k) := endpointModule (k:=k) SDE
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) FN
  letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
  let eA : A.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) := vdBIndexedLayerCoordEquiv A FN
  let g : Q ≃ₗ[I → k] (M → k) := vdBOriginalIndexedPairExteriorEquiv D E SDE
  let outer := matchingEndpointTensorRead (k:=k) FN SDE
  let u : A.carrier ⊗[I → k] Q := x ⊗ₜ[I → k] t
  have hg : g.toAddEquiv = TAdd :=
    vdBOriginalIndexedPairExteriorEquiv_toAddEquiv D E SDE
  have hr : g t p.val.2 = TAdd t p.val.2 :=
    congrArg (fun a : Q ≃+ (M → k) => a t p.val.2) hg
  change outer (TensorProduct.map eA.toLinearMap g.toLinearMap u) p =
    A.read x p.val.1 * (D.read y p.val.2.val.1 * E.read z p.val.2.val.2)
  calc
    _ = outer (eA x ⊗ₜ[I → k] g t) p :=
      congrArg (fun w => outer w p) (TensorProduct.map_tmul eA.toLinearMap g.toLinearMap x t)
    _ = A.read x p.val.1 * g t p.val.2 :=
      matchingEndpointTensorRead_tmul FN SDE (eA x) (g t) p
    _ = _ := by rw [hr, hp]

#print axioms vdBOriginalIndexedTripleRightMatchingEquiv_nested_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
