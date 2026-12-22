import HigherReconstruction.DiagonalWalkNativeHochTensor31

/-! The same strict dg embedding acts on original composable shapes,
their actual tuples, and their ordinary tensors. On pure inputs the
two word-level constructions are definitionally the same maps. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TensorProduct
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) {x y : S}
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 149000

def nativeHochShapeMap31 (s : NativeHochShape31 S x y) :
    NativeHochShape31 T (F.obj x) (F.obj y) :=
  NativeHochShape31.rec (motive:=fun y _ => NativeHochShape31 T (F.obj x) (F.obj y))
    (.nil (F.obj x)) (fun {_ z} p _ ih => .cons (z:=F.obj z) p ih) s

theorem nativeHochShapeMap_deg31 (s : NativeHochShape31 S x y) :
    nativeHochDeg31 (nativeHochShapeMap31 F s)=nativeHochDeg31 s := by
  induction s with
  | nil => rfl
  | cons p s ih => exact congrArg (p-1+·) ih

def nativeHochTupleMap31 (s : NativeHochShape31 S x y) :
    nativeHochTuple31 L s → nativeHochTuple31 M (nativeHochShapeMap31 F s) :=
  NativeHochShape31.rec
    (motive:=fun _ s => nativeHochTuple31 L s → nativeHochTuple31 M (nativeHochShapeMap31 F s))
    (fun _ => PUnit.unit) (fun {y z} p _ ih a => (F.push y z p a.1,ih a.2)) s

theorem nativeHochFill_map31 (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    (nativeHochFill31 L s a).map F =
      nativeHochFill31 M (nativeHochShapeMap31 F s) (nativeHochTupleMap31 F s a) := by
  induction s with
  | nil => rfl
  | @cons y z p s ih => exact congrArg (Walk.cons (F.push y z p a.1)) (ih a.2)

def nativeHochTensorMap31 (s : NativeHochShape31 S x y) :
    nativeHochTensor31 L s →ₗ[k] nativeHochTensor31 M (nativeHochShapeMap31 F s) :=
  NativeHochShape31.rec (motive:=fun _ s =>
    nativeHochTensor31 L s →ₗ[k] nativeHochTensor31 M (nativeHochShapeMap31 F s))
    LinearMap.id (fun {y z} p _ ih => TensorProduct.map (F.push y z p) ih) s

theorem nativeHochTensorMap_pure31 (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    nativeHochTensorMap31 F s (nativeHochPureTensor31 s a)=
      nativeHochPureTensor31 (nativeHochShapeMap31 F s) (nativeHochTupleMap31 F s a) := by
  induction s with
  | nil => rfl
  | @cons y z p s ih =>
      change TensorProduct.map (F.push y z p) (nativeHochTensorMap31 F s)
        (a.1 ⊗ₜ[k] nativeHochPureTensor31 s a.2)=
          F.push y z p a.1 ⊗ₜ[k] nativeHochPureTensor31 (nativeHochShapeMap31 F s) (nativeHochTupleMap31 F s a.2)
      rw [TensorProduct.map_tmul,ih a.2]

#print axioms nativeHochShapeMap_deg31
#print axioms nativeHochFill_map31
#print axioms nativeHochTensorMap_pure31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
