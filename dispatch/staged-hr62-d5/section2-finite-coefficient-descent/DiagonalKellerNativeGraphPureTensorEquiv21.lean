import HigherReconstruction.DiagonalWalkNativeHochTensorMap31
import HigherReconstruction.DiagonalGraphTable

/-! The left and right full color inclusions induce actual linear
equivalences on the existing homogeneous native tensors. Each pure
input reads the old tuple map in the same order. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {x y : S}

def nativeHochTensorPushEquiv21 (F : L.Embedding M)
    (e : ∀ a b p, (L.hom a b).X p ≃ₗ[k] (M.hom (F.obj a) (F.obj b)).X p)
    (s : NativeHochShape31 S x y) :
    nativeHochTensor31 L s ≃ₗ[k] nativeHochTensor31 M (nativeHochShapeMap31 F s) :=
  NativeHochShape31.rec
    (motive:=fun _ s => nativeHochTensor31 L s ≃ₗ[k] nativeHochTensor31 M (nativeHochShapeMap31 F s))
    (LinearEquiv.refl k (ULift.{v} k))
    (fun {a b} p _ ih => TensorProduct.congr (e a b p) ih) s

theorem nativeHochTensorPushEquiv_pure21 (F : L.Embedding M)
    (e : ∀ a b p, (L.hom a b).X p ≃ₗ[k] (M.hom (F.obj a) (F.obj b)).X p)
    (he : ∀ a b p (x : (L.hom a b).X p), e a b p x=F.push a b p x)
    (s : NativeHochShape31 S x y) : ∀ (a : nativeHochTuple31 L s),
    nativeHochTensorPushEquiv21 F e s (nativeHochPureTensor31 (L:=L) s a) =
      nativeHochPureTensor31 (L:=M) (nativeHochShapeMap31 F s) (nativeHochTupleMap31 F s a) := by
  induction s with
  | nil =>
    intro a
    rfl
  | @cons c b p s ih =>
    intro a
    change TensorProduct.congr (e c b p) (nativeHochTensorPushEquiv21 F e s)
        (a.1 ⊗ₜ[k] nativeHochPureTensor31 (L:=L) s a.2) =
      F.push c b p a.1 ⊗ₜ[k]
        nativeHochPureTensor31 (L:=M) (nativeHochShapeMap31 F s) (nativeHochTupleMap31 F s a.2)
    rw [TensorProduct.congr_tmul,he,ih]

#print axioms nativeHochTensorPushEquiv21
#print axioms nativeHochTensorPushEquiv_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

private def nativeGraphLeftEdgeEquiv21 (a b : S) (p : ℤ) :
    (L.hom a b).X p ≃ₗ[k] ((glue F).hom ((left F).obj a) ((left F).obj b)).X p :=
  LinearEquiv.refl k ((L.hom a b).X p)

private def nativeGraphRightEdgeEquiv21 (a b : T) (p : ℤ) :
    (M.hom a b).X p ≃ₗ[k] ((glue F).hom ((right F).obj a) ((right F).obj b)).X p :=
  LinearEquiv.refl k ((M.hom a b).X p)

def nativeGraphLeftTensorEquiv21 {a b : S} (s : NativeHochShape31 S a b) :
    nativeHochTensor31 L s ≃ₗ[k] nativeHochTensor31 (glue F) (nativeHochShapeMap31 (left F) s) :=
  nativeHochTensorPushEquiv21 (left F) (nativeGraphLeftEdgeEquiv21 F) s

def nativeGraphRightTensorEquiv21 {a b : T} (s : NativeHochShape31 T a b) :
    nativeHochTensor31 M s ≃ₗ[k] nativeHochTensor31 (glue F) (nativeHochShapeMap31 (right F) s) :=
  nativeHochTensorPushEquiv21 (right F) (nativeGraphRightEdgeEquiv21 F) s

theorem nativeGraphLeftTensorEquiv_pure21 {a b : S} (s : NativeHochShape31 S a b)
    (x : nativeHochTuple31 L s) :
    nativeGraphLeftTensorEquiv21 F s (nativeHochPureTensor31 (L:=L) s x) =
      nativeHochPureTensor31 (L:=glue F) (nativeHochShapeMap31 (left F) s) (nativeHochTupleMap31 (left F) s x) :=
  nativeHochTensorPushEquiv_pure21 (left F) (nativeGraphLeftEdgeEquiv21 F) (fun _ _ _ _ => rfl) s x

theorem nativeGraphRightTensorEquiv_pure21 {a b : T} (s : NativeHochShape31 T a b)
    (x : nativeHochTuple31 M s) :
    nativeGraphRightTensorEquiv21 F s (nativeHochPureTensor31 (L:=M) s x) =
      nativeHochPureTensor31 (L:=glue F) (nativeHochShapeMap31 (right F) s) (nativeHochTupleMap31 (right F) s x) :=
  nativeHochTensorPushEquiv_pure21 (right F) (nativeGraphRightEdgeEquiv21 F) (fun _ _ _ _ => rfl) s x

#print axioms nativeGraphLeftTensorEquiv_pure21
#print axioms nativeGraphRightTensorEquiv_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
