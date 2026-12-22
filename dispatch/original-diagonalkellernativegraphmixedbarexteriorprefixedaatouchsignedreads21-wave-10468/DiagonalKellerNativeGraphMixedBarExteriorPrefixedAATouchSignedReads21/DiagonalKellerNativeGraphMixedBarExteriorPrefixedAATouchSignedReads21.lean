import HigherReconstruction.DiagonalKellerNativeHochAppendTensor21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarPureAATouchSignedAssoc21

/-! Read the overlapping A/A coefficients at a given original
prefix in the same graded exterior total. Prefix and suffix tensors,
P and B, both exterior arrows and the total degree are unchanged.
The only transport between the two output reads is the associative
equality of their literal merged degrees. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorAPrefixedScalarRead21 {b₀ : T} {a₀ a₃ a₄ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (v : NativeHochShape31 S a₃ a₄) (N j r d : ℤ)
    (o : (L.hom a₄ a).X j) (W : nativeHochTensor31 L v) (U : nativeHochTensor31 L I.aPrefix)
    (Y : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) :
    (L.hom a₀ a₃).X d →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b N :=
  let s := NativeHochShape31.cons (z:=a₃) d I.aPrefix
  let J : NativeGraphKellerIndex21 b₀ a₄ :=
    ⟨I.cutA,I.cutB,nativeHochShapeAppend31 v s,I.middleDegree,I.bSuffix⟩
  let C := (L.hom a₀ a₃).X d
  let A := nativeHochTensor31 L I.aPrefix
  let Q := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix
  let E := NativeGraphKellerCellInput21 F J
  let O := (L.hom a₄ a).X j
  let R := (M.hom b b₀).X r
  let putHead : C →ₗ[k] nativeHochTensor31 L s := (TensorProduct.mk k C A).flip U
  let putPrefix : nativeHochTensor31 L s →ₗ[k] nativeHochTensor31 L J.aPrefix :=
    (nativeHochAppendTensorEquiv21 (L:=L) v s).toLinearMap.comp
      (TensorProduct.mk k (nativeHochTensor31 L v) (nativeHochTensor31 L s) W)
  let putInside : nativeHochTensor31 L J.aPrefix →ₗ[k] E :=
    (TensorProduct.mk k (nativeHochTensor31 L J.aPrefix) Q).flip Y
  let putOutside := (TensorProduct.mk k O (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y)
  (nativeKellerMixedBarExteriorTotalRead21 F a b N J j r).comp
    (putOutside.comp (putInside.comp (putPrefix.comp putHead)))

theorem nativeKellerMixedBarExteriorAPrefixedScalarRead_pure21 {b₀ : T} {a₀ a₃ a₄ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (v : NativeHochShape31 S a₃ a₄) (N j r d : ℤ)
    (o : (L.hom a₄ a).X j) (W : nativeHochTuple31 L v) (U : nativeHochTuple31 L I.aPrefix)
    (Y : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) (c : (L.hom a₀ a₃).X d) :
    let s := NativeHochShape31.cons (z:=a₃) d I.aPrefix
    let J : NativeGraphKellerIndex21 b₀ a₄ :=
      ⟨I.cutA,I.cutB,nativeHochShapeAppend31 v s,I.middleDegree,I.bSuffix⟩
    nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r d o
      (nativeHochPureTensor31 (L:=L) v W) (nativeHochPureTensor31 (L:=L) I.aPrefix U) Y y c =
    nativeKellerMixedBarExteriorTotalRead21 F a b N J j r
      (o ⊗ₜ[k] ((nativeHochPureTensor31 (L:=L) J.aPrefix (nativeHochTupleAppend31 (L:=L) v s W (c,U)) ⊗ₜ[k] Y)
        ⊗ₜ[k] y)) := by
  intro s J
  let put (q : nativeHochTensor31 L J.aPrefix) :=
    nativeKellerMixedBarExteriorTotalRead21 F a b N J j r (o ⊗ₜ[k] ((q ⊗ₜ[k] Y) ⊗ₜ[k] y))
  change put (nativeHochAppendTensorEquiv21 (L:=L) v s
    (nativeHochPureTensor31 (L:=L) v W ⊗ₜ[k] nativeHochPureTensor31 (L:=L) s (c,U))) =
    put (nativeHochPureTensor31 (L:=L) J.aPrefix (nativeHochTupleAppend31 (L:=L) v s W (c,U)))
  exact congrArg put (nativeHochAppendTensorEquiv_pure21 (L:=L) v s W (c,U))

private theorem prefixedAA_scalarTransport21 {b₀ : T} {a₀ a₂ a₃ a₄ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (v : NativeHochShape31 S a₃ a₄) (N j r α : ℤ)
    (o : (L.hom a₄ a).X j) (W : nativeHochTensor31 L v) (U : nativeHochTensor31 L I.aPrefix)
    (Y : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) {p s d : ℤ} (h : p+s=d)
    (x₀ : (L.hom a₂ a₃).X p) (x₁ : (L.hom a₀ a₂).X s) :
    nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r (p+s) o W U Y y
      (twist α (L.m (rfl : p+s=p+s) x₀ x₁)) =
    nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r d o W U Y y
      (twist α (L.m h x₀ x₁)) := by
  cases h
  rfl

theorem nativeKellerMixedBarExteriorPrefixedAATouch_signedReads21 {b₀ : T} {a₀ a₁ a₂ a₃ a₄ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (v : NativeHochShape31 S a₃ a₄) (N j r d p q s : ℤ)
    (o : (L.hom a₄ a).X j) (W : nativeHochTensor31 L v) (U : nativeHochTensor31 L I.aPrefix)
    (Y : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r)
    (x₀ : (L.hom a₂ a₃).X p) (x₁ : (L.hom a₁ a₂).X q) (x₂ : (L.hom a₀ a₁).X s) :
    let θ := d+nativeHochDeg31 v
    let u := twist (θ+(p-1)) (L.m (rfl : p+q=p+q) x₀ x₁)
    let z := twist (θ+(p-1)+(q-1)) (L.m (rfl : q+s=q+s) x₁ x₂)
    let l := twist (θ+(p+q-1)) (L.m (rfl : (p+q)+s=(p+q)+s) u x₂)
    let r' := twist (θ+(p-1)) (L.m (rfl : p+(q+s)=p+(q+s)) x₀ z)
    nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r ((p+q)+s) o W U Y y l+
      nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r (p+(q+s)) o W U Y y r'=0 := by
  intro θ u z l r'
  let h : p+(q+s)=(p+q)+s := (add_assoc p q s).symm
  let v' := twist (θ+(p-1)) (L.m h x₀ z)
  let read := nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r ((p+q)+s) o W U Y y
  have hTransport : nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r (p+(q+s)) o W U Y y r'=read v' :=
    prefixedAA_scalarTransport21 F a b I v N j r (θ+(p-1)) o W U Y y h x₀ z
  have hSign : l+v'=0 := nativeKellerMixedPureAATouch_signedAssoc21 F θ p q s x₀ x₁ x₂
  calc
    _ = read l+read v' := congrArg (fun t => read l+t) hTransport
    _ = read (l+v') := (map_add read _ _).symm
    _ = _ := (congrArg read hSign).trans (map_zero read)

#print axioms nativeKellerMixedBarExteriorAPrefixedScalarRead21
#print axioms nativeKellerMixedBarExteriorAPrefixedScalarRead_pure21
#print axioms nativeKellerMixedBarExteriorPrefixedAATouch_signedReads21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
