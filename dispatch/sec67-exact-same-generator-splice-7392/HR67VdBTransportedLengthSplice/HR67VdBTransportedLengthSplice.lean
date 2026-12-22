import HigherReconstruction.HR67VdBIndexedLayerSpliceScalars
import HigherReconstruction.HR67VdBOriginalLengthBalancedMap

/-! The transported splice candidate uses the very same indexed
carriers. Its input is balanced using the first layer's right
action and the second layer's left action. Its output uses the
middle action of this cut. No recursive multiplication is asserted. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {n m : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n) (B : VdBLeftIndexedLayer (k:=k) q m)
  (C : VdBLeftIndexedLayer (k:=k) q (n+m))

def vdBTransportedLengthSplice :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup B.carrier := B.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) B.carrier := B.left
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle q n m)
    (A.carrier ⊗[I → k] B.carrier) →ₗ[I → k] C.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup B.carrier := B.add
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) B.carrier := B.left
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle q n m)
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  letI : Module (I → k) (OriginalLengthWord q m → k) :=
    endpointModule (k:=k) (originalWordStart q m)
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) :=
    endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
  let eA : A.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) :=
    vdBIndexedLayerCoordEquiv A (originalWordFinish q n)
  let eC : C.carrier ≃ₗ[I → k] (OriginalLengthWord q (n+m) → k) :=
    vdBIndexedLayerCoordEquiv C (vdBOriginalLengthCutMiddle q n m)
  exact eC.symm.toLinearMap.comp ((vdBOriginalLengthBalancedMap (k:=k) q n m).comp
    (TensorProduct.map eA.toLinearMap B.coords.toLinearMap))

theorem vdBTransportedLengthSplice_tmul_read (x : A.carrier) (y : B.carrier)
    (p : OriginalLengthWord q (n+m)) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup B.carrier := B.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) B.carrier := B.left
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle q n m)
    C.read (vdBTransportedLengthSplice A B C (x ⊗ₜ[I → k] y)) p =
      A.read x (vdBOriginalLengthCutAt q n m p).val.1 *
        B.read y (vdBOriginalLengthCutAt q n m p).val.2 := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup B.carrier := B.add
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) B.carrier := B.left
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C (vdBOriginalLengthCutMiddle q n m)
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  letI : Module (I → k) (OriginalLengthWord q m → k) :=
    endpointModule (k:=k) (originalWordStart q m)
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) :=
    endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
  let eA : A.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) :=
    vdBIndexedLayerCoordEquiv A (originalWordFinish q n)
  let eC : C.carrier ≃ₗ[I → k] (OriginalLengthWord q (n+m) → k) :=
    vdBIndexedLayerCoordEquiv C (vdBOriginalLengthCutMiddle q n m)
  let L := vdBOriginalLengthBalancedMap (k:=k) q n m
  let f := TensorProduct.map eA.toLinearMap B.coords.toLinearMap
  change eC (eC.symm (L (f (x ⊗ₜ[I → k] y)))) p = _
  calc
    _ = L (f (x ⊗ₜ[I → k] y)) p := congrFun (eC.apply_symm_apply _) p
    _ = L ((A.read x) ⊗ₜ[I → k] (B.read y)) p := congrArg (fun z => L z p)
      (TensorProduct.map_tmul eA.toLinearMap B.coords.toLinearMap x y)
    _ = _ := vdBOriginalLengthBalancedMap_tmul q n m (A.read x) (B.read y) p

#print axioms vdBTransportedLengthSplice
#print axioms vdBTransportedLengthSplice_tmul_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
