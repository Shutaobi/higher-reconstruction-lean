import HigherReconstruction.DiagonalKellerNativeHochBarSideFace21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnary21
import HigherReconstruction.DiagonalKellerNativeGraphMixedArity21

/-! Enumerate the independently signed unary faces in the actual
order of a single native side shape. Passing a slot advances the
accumulated suspended degree by p-1. There is one entry per slot,
even when a slot map is zero or its target agrees with another. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerBarSideUnaryHead21 (N : Table.{u,max u v,w} k S) {x y z : S}
    (s : NativeHochShape31 S x y) (d p : ℤ) :
    NativeKellerBarSideFace21 N (.cons (z:=z) p s) where
  target := .cons (z:=z) (p+1) s
  rises := by
    change p+1-1+nativeHochDeg31 s=(p-1+nativeHochDeg31 s)+1
    omega
  linear := TensorProduct.map (nativeKellerBarSideSlotD21 N (a:=y) (b:=z) d p) LinearMap.id

def nativeKellerBarSideUnaryFaces21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) : ℤ → List (NativeKellerBarSideFace21 N s) :=
  NativeHochShape31.rec
    (motive:=fun _ t => ℤ → List (NativeKellerBarSideFace21 N t))
    (fun _ => [])
    (fun {_ z} p t ih d =>
      nativeKellerBarSideUnaryHead21 N (z:=z) t d p ::
        (ih (d+(p-1))).map (nativeKellerBarSideFacePrepend21 N (z:=z) p)) s

theorem nativeKellerBarSideUnaryFaces_cons21 (N : Table.{u,max u v,w} k S) {x y z : S}
    (s : NativeHochShape31 S x y) (d p : ℤ) :
    nativeKellerBarSideUnaryFaces21 N (.cons (z:=z) p s) d =
      nativeKellerBarSideUnaryHead21 N (z:=z) s d p ::
        (nativeKellerBarSideUnaryFaces21 N s (d+(p-1))).map (nativeKellerBarSideFacePrepend21 N (z:=z) p) :=
  rfl

theorem nativeKellerBarSideUnaryFaces_count21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) : ∀ d : ℤ,
      (nativeKellerBarSideUnaryFaces21 N s d).length = nativeHochLength31 s := by
  induction s with
  | nil =>
    intro d
    rfl
  | @cons y z p s ih =>
    intro d
    change (nativeKellerBarSideUnaryFaces21 N (.cons (z:=z) p s) d).length = nativeHochLength31 s+1
    rw [nativeKellerBarSideUnaryFaces_cons21,List.length_cons,List.length_map,ih]

theorem nativeKellerBarSideUnaryHead_pure21 (N : Table.{u,max u v,w} k S) {x y z : S} {p : ℤ}
    (s : NativeHochShape31 S x y) (d : ℤ) (a : (N.hom y z).X p) (b : nativeHochTuple31 N s) :
    (nativeKellerBarSideUnaryHead21 N (z:=z) s d p).linear
      (nativeHochPureTensor31 (L:=N) (.cons (z:=z) p s) (a,b)) =
      (-twist d ((N.hom y z).d p a)) ⊗ₜ[k] nativeHochPureTensor31 (L:=N) s b := by
  change (TensorProduct.map (nativeKellerBarSideSlotD21 N (a:=y) (b:=z) d p) LinearMap.id)
      (a ⊗ₜ[k] nativeHochPureTensor31 (L:=N) s b) =
    (-twist d ((N.hom y z).d p a)) ⊗ₜ[k] nativeHochPureTensor31 (L:=N) s b
  rw [TensorProduct.map_tmul,LinearMap.id_apply,nativeKellerBarSideSlotD_apply21]

#print axioms nativeKellerBarSideUnaryFaces_cons21
#print axioms nativeKellerBarSideUnaryFaces_count21
#print axioms nativeKellerBarSideUnaryHead_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
