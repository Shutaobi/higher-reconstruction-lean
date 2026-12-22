import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightExterior21

/-! The true right extra degeneracy, appending the old B exterior
at the source end of the original B word. It is the inverse of
the checked last-B split on the whole literal mixed input, then
the insertion of the original exterior identity at b. No order
reversal or new P_F slot is involved. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightRawExtra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 :=
  let O := (L.hom a₁ a).X j
  let C := NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r)
  let R := (M.hom b b).X 0
  let ins := (TensorProduct.mk k C R).flip (M.id b)
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (ins.comp (nativeKellerMixedLastBSplit21 F I b r).symm.toLinearMap)

theorem nativeKellerMixedBarExteriorRightRawExtra_read21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : NativeGraphKellerCellInput21 F I) (e : (M.hom b b₁).X r) :
    nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r (o ⊗ₜ[k] (x ⊗ₜ[k] e)) =
      o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b r).symm (x ⊗ₜ[k] e)) ⊗ₜ[k] M.id b) := by
  let O := (L.hom a₁ a).X j
  let C := NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r)
  let R := (M.hom b b).X 0
  let ins := (TensorProduct.mk k C R).flip (M.id b)
  let f := ins.comp (nativeKellerMixedLastBSplit21 F I b r).symm.toLinearMap
  exact TensorProduct.map_tmul (LinearMap.id : O →ₗ[k] O) f o (x ⊗ₜ[k] e)

theorem nativeKellerMixedBarExteriorRightRawExtra_pure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (y : nativeHochTuple31 M I.bSuffix) (e : (M.hom b b₁).X r) :
    let W := nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) r (.nil b))
    let Y₀ := nativeHochPureTensor31 (L:=M) I.bSuffix y
    let Y₁ := nativeHochPureTensor31 (L:=M) W
      (nativeHochTupleAppend31 I.bSuffix (.cons (z:=b₁) r (.nil b)) y (e,PUnit.unit))
    nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
      (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] Y₀)) ⊗ₜ[k] e)) =
      o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] Y₁)) ⊗ₜ[k] M.id b) := by
  intro W Y₀ Y₁
  let E := nativeKellerMixedLastBSplit21 F I b r
  have hE : E (x ⊗ₜ[k] (z ⊗ₜ[k] Y₁)) = (x ⊗ₜ[k] (z ⊗ₜ[k] Y₀)) ⊗ₜ[k] e :=
    nativeKellerMixedLastBSplit_pure21 F I x z y e
  have hInv : E.symm ((x ⊗ₜ[k] (z ⊗ₜ[k] Y₀)) ⊗ₜ[k] e) = x ⊗ₜ[k] (z ⊗ₜ[k] Y₁) :=
    (congrArg E.symm hE.symm).trans (E.symm_apply_apply _)
  exact (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j r o (x ⊗ₜ[k] (z ⊗ₜ[k] Y₀)) e).trans
    (congrArg (fun t => o ⊗ₜ[k] (t ⊗ₜ[k] M.id b)) hInv)

def nativeKellerMixedBarExteriorRightExtra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 :=
  -(twist (j+nativeGraphKellerCellOutDegree21 I 0)
    (nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r))

theorem nativeKellerMixedBarExteriorRightExtra_degree21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedAppendLastB21 I b r) j 0+1 =
      nativeKellerMixedBarExteriorDegree21 I j r := by
  have h := nativeKellerMixedRightOuterDegree21 I b r 0
  change j+(nativeGraphKellerCellOutDegree21 (nativeKellerMixedAppendLastB21 I b r) 0+0)+1 =
    j+(nativeGraphKellerCellOutDegree21 I 0+r)
  unfold nativeGraphKellerCellOutDegree21 at h ⊢
  omega

#print axioms nativeKellerMixedBarExteriorRightRawExtra21
#print axioms nativeKellerMixedBarExteriorRightRawExtra_read21
#print axioms nativeKellerMixedBarExteriorRightRawExtra_pure21
#print axioms nativeKellerMixedBarExteriorRightExtra21
#print axioms nativeKellerMixedBarExteriorRightExtra_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
