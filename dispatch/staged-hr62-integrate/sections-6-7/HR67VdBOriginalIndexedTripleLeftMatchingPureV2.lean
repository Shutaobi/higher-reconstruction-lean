import HigherReconstruction.HR67VdBOriginalIndexedTripleMatchingEquiv

/-! The actual left-associated tensor's matching equivalence reads
a nested pure tensor on the same three original ordered words.
The second balancing uses the pulled terminal label of the inner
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

local notation "Q" => A.carrier ⊗[I → k] D.carrier
local notation "M" => VdBOriginalLengthJunction q n m
local notation "JL" => VdBOriginalTripleJunctionLeft q n m r
local notation "FN" => originalWordFinish q n
local notation "SM" => originalWordStart q m
local notation "SR" => originalWordStart q r
local notation "FAD" => (fun p : M => originalWordFinish q m (Prod.snd (Subtype.val p)))
local notation "ML" => matchingEndpointLabel FAD SR

theorem vdBOriginalIndexedTripleLeftMatchingEquiv_nested_tmul
    (x : A.carrier) (y : D.carrier) (z : E.carrier) (p : JL) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup E.carrier := E.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) E.carrier := E.left
    let t : Q := x ⊗ₜ[I → k] y
    letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
    letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
    vdBOriginalIndexedTripleLeftMatchingEquiv A D E
        (show Q ⊗[I → k] E.carrier from t ⊗ₜ[I → k] z) p =
      (A.read x p.val.1.val.1 * D.read y p.val.1.val.2) * E.read z p.val.2 := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) E.carrier := E.left
  let t : Q := x ⊗ₜ[I → k] y
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) FN
  letI : Module (I → k) (OriginalLengthWord q m → k) := endpointModule (k:=k) SM
  letI : Module (I → k) (M → k) := endpointModule (k:=k) (matchingEndpointLabel FN SM)
  let eA : A.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) := vdBIndexedLayerCoordEquiv A FN
  let T : Q ≃ₗ[I → k] (M → k) := vdBOriginalIndexedPairMatchingEquiv A D
  let TAdd : Q ≃+ (M → k) := T.toAddEquiv
  let f := TensorProduct.map eA.toLinearMap D.coords.toLinearMap
  let read := matchingEndpointTensorRead (k:=k) FN SM
  have hT : T.toLinearMap = read.comp f := vdBOriginalIndexedPairMatchingEquiv_toLinearMap A D
  have hp : TAdd t p.val.1 = A.read x p.val.1.val.1 * D.read y p.val.1.val.2 := by
    calc
      _ = read (f t) p.val.1 :=
        congrArg (fun g : Q →ₗ[I → k] (M → k) => g t p.val.1) hT
      _ = read (eA x ⊗ₜ[I → k] D.coords y) p.val.1 :=
        congrArg (fun w => read w p.val.1) (TensorProduct.map_tmul eA.toLinearMap D.coords.toLinearMap x y)
      _ = _ := matchingEndpointTensorRead_tmul FN SM (eA x) (D.coords y) p.val.1
  letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
  letI : Module (I → k) (M → k) := endpointModule (k:=k) FAD
  letI : Module (I → k) (OriginalLengthWord q r → k) := endpointModule (k:=k) SR
  letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
  let g : Q ≃ₗ[I → k] (M → k) := vdBOriginalIndexedPairExteriorEquiv A D FAD
  let outer := matchingEndpointTensorRead (k:=k) FAD SR
  let u : Q ⊗[I → k] E.carrier := t ⊗ₜ[I → k] z
  have hg : g.toAddEquiv = TAdd :=
    vdBOriginalIndexedPairExteriorEquiv_toAddEquiv A D FAD
  have hr : g t p.val.1 = TAdd t p.val.1 :=
    congrArg (fun a : Q ≃+ (M → k) => a t p.val.1) hg
  change outer (TensorProduct.map g.toLinearMap E.coords.toLinearMap u) p =
    (A.read x p.val.1.val.1 * D.read y p.val.1.val.2) * E.read z p.val.2
  calc
    _ = outer (g t ⊗ₜ[I → k] E.coords z) p :=
      congrArg (fun w => outer w p) (TensorProduct.map_tmul g.toLinearMap E.coords.toLinearMap t z)
    _ = g t p.val.1 * E.read z p.val.2 :=
      matchingEndpointTensorRead_tmul FAD SR (g t) (E.coords z) p
    _ = _ := by rw [hr, hp]

#print axioms vdBOriginalIndexedTripleLeftMatchingEquiv_nested_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
