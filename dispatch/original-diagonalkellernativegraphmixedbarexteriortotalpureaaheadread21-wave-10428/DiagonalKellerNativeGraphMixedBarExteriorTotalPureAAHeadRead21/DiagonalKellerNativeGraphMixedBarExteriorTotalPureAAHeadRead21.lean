import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizSuccessor21

/-! Read two pure A faces in the actual original exterior total.
The head-coordinate reader varies only the literal head degree, so the
associator's two outputs can be compared inside the same Total degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalInsideAA_pair_read21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (A : NativeKellerBarSideFace21 L i.inner.aPrefix) (H : NativeKellerBarSideFace21 L A.target)
    (o : (L.hom i.leftEnd a).X i.leftDegree)
    (v : nativeHochTensor31 L i.inner.aPrefix)
    (Y : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree ⊗[k]
      nativeHochTensor31 M i.inner.bSuffix)
    (y : (M.hom b i.rightEnd).X i.rightDegree) :
    let U := nativeKellerMixedInternalFaceFromA21 F i.inner A
    let V := nativeKellerMixedInternalFaceFromA21 F U.target H
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let g := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear (o ⊗ₜ[k] ((v ⊗ₜ[k] Y) ⊗ₜ[k] y))) =
      nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target i.leftDegree i.rightDegree
        (o ⊗ₜ[k] (((H.linear (A.linear v)) ⊗ₜ[k] Y) ⊗ₜ[k] y)) := by
  intro U V f g
  have hU : U.linear (v ⊗ₜ[k] Y)=A.linear v ⊗ₜ[k] Y :=
    TensorProduct.map_tmul A.linear LinearMap.id v Y
  have hV : V.linear (A.linear v ⊗ₜ[k] Y)=H.linear (A.linear v) ⊗ₜ[k] Y :=
    TensorProduct.map_tmul H.linear LinearMap.id (A.linear v) Y
  exact (nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i U V o (v ⊗ₜ[k] Y) y).trans
    (congrArg (fun q => nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1)
      V.target i.leftDegree i.rightDegree (o ⊗ₜ[k] (q ⊗ₜ[k] y)))
      ((congrArg V.linear hU).trans hV))

def nativeKellerMixedBarExteriorAHeadScalarRead21 {b₀ : T} {a₀ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (N j r d : ℤ)
    (o : (L.hom a₃ a).X j) (U : nativeHochTensor31 L I.aPrefix)
    (Y : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) :
    (L.hom a₀ a₃).X d →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b N :=
  let J := nativeGraphKellerIndexPrepend21 a₃ d I
  let C := (L.hom a₀ a₃).X d
  let A := nativeHochTensor31 L I.aPrefix
  let Q := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix
  let E := NativeGraphKellerCellInput21 F J
  let O := (L.hom a₃ a).X j
  let R := (M.hom b b₀).X r
  let putHead := (TensorProduct.mk k C A).flip U
  let putInside : (C ⊗[k] A) →ₗ[k] E := (TensorProduct.mk k (C ⊗[k] A) Q).flip Y
  let putOutside := (TensorProduct.mk k O (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y)
  (nativeKellerMixedBarExteriorTotalRead21 F a b N J j r).comp
    (putOutside.comp (putInside.comp putHead))

theorem nativeKellerMixedBarExteriorAHeadScalarRead_mergeDegree21 {b₀ : T} {a₀ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (N j r α : ℤ) {p q d : ℤ} (e : p+q=d)
    (o : (L.hom a₃ a).X j) (U : nativeHochTensor31 L I.aPrefix)
    (Y : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) (x₀ : (L.hom a₂ a₃).X p) (x₁ : (L.hom a₀ a₂).X q) :
    nativeKellerMixedBarExteriorAHeadScalarRead21 F a b I N j r (p+q) o U Y y
      (twist α (L.m (rfl : p+q=p+q) x₀ x₁)) =
    nativeKellerMixedBarExteriorAHeadScalarRead21 F a b I N j r d o U Y y
      (twist α (L.m e x₀ x₁)) := by
  cases e
  rfl

#print axioms nativeKellerMixedBarExteriorTotalInsideAA_pair_read21
#print axioms nativeKellerMixedBarExteriorAHeadScalarRead21
#print axioms nativeKellerMixedBarExteriorAHeadScalarRead_mergeDegree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
