import HigherReconstruction.HR67VdBTransportedLengthSplice
import HigherReconstruction.HR67VdBOriginalIndexedPairMatchingEquiv

/-! Read the existing splice on *every* original balanced input, by
pulling its genuine matching coefficient back along the literal cut.
This is not a new product or just the pure-tensor calculation. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
  {q : GradedQuiver I J} {n m : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n)
  (D : VdBLeftIndexedLayer (k:=k) q m)
  (C : VdBLeftIndexedLayer (k:=k) q (n+m))

local notation "M" => VdBOriginalLengthJunction q n m
local notation "Q" => A.carrier ⊗[I → k] D.carrier
local notation "FN" => originalWordFinish q n
local notation "SM" => originalWordStart q m
local notation "Middle" => matchingEndpointLabel FN SM
local notation "Cut" => vdBOriginalLengthCutAt q n m
local notation "CutMid" => vdBOriginalLengthCutMiddle q n m

theorem vdBTransportedLengthSplice_matching_read :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C CutMid
    letI : Module (I → k) (M → k) := endpointModule (k:=k) Middle
    ∀ (x : Q) (p : OriginalLengthWord q (n+m)),
      C.read (vdBTransportedLengthSplice A D C x) p =
        vdBOriginalIndexedPairMatchingEquiv A D x (Cut p) := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C CutMid
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) FN
  letI : Module (I → k) (OriginalLengthWord q m → k) := endpointModule (k:=k) SM
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) := endpointModule (k:=k) CutMid
  letI : Module (I → k) (M → k) := endpointModule (k:=k) Middle
  let eA : A.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) := vdBIndexedLayerCoordEquiv A FN
  let eC : C.carrier ≃ₗ[I → k] (OriginalLengthWord q (n+m) → k) := vdBIndexedLayerCoordEquiv C CutMid
  let E : Q ≃ₗ[I → k] (M → k) := vdBOriginalIndexedPairMatchingEquiv A D
  let read := matchingEndpointTensorRead (k:=k) FN SM
  let f := TensorProduct.map eA.toLinearMap D.coords.toLinearMap
  let cutPull := vdBOriginalLengthCutPull (k:=k) q n m
  have hE : E.toLinearMap = read.comp f := vdBOriginalIndexedPairMatchingEquiv_toLinearMap A D
  change ∀ (x : Q) (p : OriginalLengthWord q (n+m)),
    C.read (vdBTransportedLengthSplice A D C x) p = E x (Cut p)
  intro x p
  calc
    _ = cutPull (read (f x)) p := by
      change eC (eC.symm (cutPull (read (f x)))) p = _
      exact congrFun (eC.apply_symm_apply _) p
    _ = read (f x) (Cut p) := rfl
    _ = _ := (congrArg (fun g : Q →ₗ[I → k] (M → k) => g x (Cut p)) hE).symm

#print axioms vdBTransportedLengthSplice_matching_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
