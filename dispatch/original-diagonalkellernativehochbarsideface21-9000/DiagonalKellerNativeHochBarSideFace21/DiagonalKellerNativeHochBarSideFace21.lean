import HigherReconstruction.DiagonalWalkNativeHochTensor31

/-! One finite-list entry for an internal face of the actual native
side shape. It is a genuine linear map to another shape on the
same two ordered ends, with the required suspended degree rise.
Keeping an entry for each site, rather than a set of target shapes,
retains distinct contributions that happen to have the same target. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

structure NativeKellerBarSideFace21 (N : Table.{u,max u v,w} k S) {x y : S}
    (source : NativeHochShape31 S x y) where
  target : NativeHochShape31 S x y
  rises : nativeHochDeg31 target = nativeHochDeg31 source+1
  linear : nativeHochTensor31 N source →ₗ[k] nativeHochTensor31 N target

def nativeKellerBarSideFacePrepend21 (N : Table.{u,max u v,w} k S) {x y z : S}
    (p : ℤ) {s : NativeHochShape31 S x y} (J : NativeKellerBarSideFace21 N s) :
    NativeKellerBarSideFace21 N (.cons (z:=z) p s) where
  target := .cons (z:=z) p J.target
  rises := by
    change p-1+nativeHochDeg31 J.target=(p-1+nativeHochDeg31 s)+1
    rw [J.rises]
    omega
  linear := TensorProduct.map
    (LinearMap.id : (N.hom y z).X p →ₗ[k] (N.hom y z).X p) J.linear

theorem nativeKellerBarSideFacePrepend_pure21 (N : Table.{u,max u v,w} k S) {x y z : S}
    {p : ℤ} {s : NativeHochShape31 S x y} (J : NativeKellerBarSideFace21 N s)
    (a : (N.hom y z).X p) (b : nativeHochTuple31 N s) :
    (nativeKellerBarSideFacePrepend21 N (z:=z) p J).linear
      (nativeHochPureTensor31 (L:=N) (.cons (z:=z) p s) (a,b)) =
      a ⊗ₜ[k] (J.linear (nativeHochPureTensor31 (L:=N) s b)) := by
  change (TensorProduct.map (LinearMap.id : (N.hom y z).X p →ₗ[k] (N.hom y z).X p) J.linear)
      (a ⊗ₜ[k] nativeHochPureTensor31 (L:=N) s b) =
    a ⊗ₜ[k] (J.linear (nativeHochPureTensor31 (L:=N) s b))
  rw [TensorProduct.map_tmul,LinearMap.id_apply]

#print axioms nativeKellerBarSideFacePrepend21
#print axioms nativeKellerBarSideFacePrepend_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
