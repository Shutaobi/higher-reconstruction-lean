import HigherReconstruction.DiagonalKellerNativeGraphMixedBarPureAATouchSignedAssoc21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureAAHeadRead21
import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The first overlapping pair of pure A/A horizontal operations on
the actual exterior TotalD roster. Both successor operations are the
first pure A merge of the resulting shape, and the final head degree
is aligned by the actual associativity equality. The P and B factors
and both exterior arrows are untouched. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalInsideAATouch_cross21
    {n : ℤ} {b₀ : T} {a₀ a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (j p q s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ q
        (nativeGraphKellerIndexPrepend21 a₁ s I))) j r=n) :
    let T₁ := nativeGraphKellerIndexPrepend21 a₁ s I
    let T₂ := nativeGraphKellerIndexPrepend21 a₂ q T₁
    let J := nativeGraphKellerIndexPrepend21 a₃ p T₂
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₃,J,j,r,e⟩
    let site₀ : NativeKellerSidePairSite21 J.aPrefix :=
      NativeKellerSidePairSite21.head (a₁:=a₂) (a₂:=a₃) T₁.aPrefix p q
    let site₁ : NativeKellerSidePairSite21 J.aPrefix :=
      NativeKellerSidePairSite21.tail (z:=a₃) p
        (NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₂) I.aPrefix q s)
    let A₀ := nativeKellerSidePairFace21 L site₀ 0
    let A₁ := nativeKellerSidePairFace21 L site₁ 0
    let next₀ : NativeKellerSidePairSite21 A₀.target :=
      NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₃) I.aPrefix (p+q) s
    let next₁ : NativeKellerSidePairSite21 A₁.target :=
      NativeKellerSidePairSite21.head (a₁:=a₂) (a₂:=a₃) I.aPrefix p (q+s)
    let B₀ := nativeKellerSidePairFace21 L next₀ 0
    let B₁ := nativeKellerSidePairFace21 L next₁ 0
    let U₀ := nativeKellerMixedInternalFaceFromA21 F J A₀
    let U₁ := nativeKellerMixedInternalFaceFromA21 F J A₁
    let V₀ := nativeKellerMixedInternalFaceFromA21 F U₀.target B₀
    let V₁ := nativeKellerMixedInternalFaceFromA21 F U₁.target B₁
    let f₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U₀
    let f₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U₁
    let g₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₀.target V₀
    let g₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₁.target V₁
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀).comp f₀.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁).comp f₁.linear=0 := by
  intro T₁ T₂ J i site₀ site₁ A₀ A₁ next₀ next₁ B₀ B₁ U₀ U₁ V₀ V₁ f₀ f₁ g₀ g₁
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o va z vb y w
  let x₀ : (L.hom a₂ a₃).X p := va.1
  let x₁ : (L.hom a₁ a₂).X q := va.2.1
  let x₂ : (L.hom a₀ a₁).X s := va.2.2.1
  let tail : nativeHochTuple31 L I.aPrefix := va.2.2.2
  let W := nativeHochPureTensor31 (L:=L) I.aPrefix tail
  let A := nativeHochPureTensor31 (L:=L) J.aPrefix va
  let Y := z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix vb
  let α := 0+(p-1)
  let β := 0+(p-1)+(q-1)
  let β' := 0+(p+q-1)
  let D := (p+q)+s
  let D' := p+(q+s)
  let eqD : D'=D := (add_assoc p q s).symm
  let u := twist α (L.m (a:=a₁) (b:=a₂) (c:=a₃) (rfl : p+q=p+q) x₀ x₁)
  let v := twist β (L.m (a:=a₀) (b:=a₁) (c:=a₂) (rfl : q+s=q+s) x₁ x₂)
  let z₀ := twist β' (L.m (a:=a₀) (b:=a₁) (c:=a₃) (rfl : (p+q)+s=(p+q)+s) u x₂)
  let z₁ := twist α (L.m (a:=a₀) (b:=a₂) (c:=a₃) (rfl : p+(q+s)=p+(q+s)) x₀ v)
  let z₁' := twist α (L.m (a:=a₀) (b:=a₂) (c:=a₃) eqD x₀ v)
  have hTensor₀ : B₀.linear (A₀.linear A)=z₀ ⊗ₜ[k] W :=
    (congrArg B₀.linear (nativeKellerSidePairFace_pure21 L site₀ 0 va)).trans
      (nativeKellerSidePairFace_pure21 L next₀ 0 (nativeKellerSidePairTuples21 L site₀ 0 va))
  have hTensor₁ : B₁.linear (A₁.linear A)=z₁ ⊗ₜ[k] W :=
    (congrArg B₁.linear (nativeKellerSidePairFace_pure21 L site₁ 0 va)).trans
      (nativeKellerSidePairFace_pure21 L next₁ 0 (nativeKellerSidePairTuples21 L site₁ 0 va))
  let N := (n+1)+1
  let read₀ := nativeKellerMixedBarExteriorAHeadScalarRead21 F a b I N j r D o W Y y
  let read₁ := nativeKellerMixedBarExteriorAHeadScalarRead21 F a b I N j r D' o W Y y
  have h₀ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀ (f₀.linear w)=read₀ z₀ :=
    (nativeKellerMixedBarExteriorTotalInsideAA_pair_read21 F a b n i A₀ B₀ o A Y y).trans
      (congrArg (fun t : nativeHochTensor31 L B₀.target =>
        nativeKellerMixedBarExteriorTotalRead21 F a b N V₀.target j r (o ⊗ₜ[k] ((t ⊗ₜ[k] Y) ⊗ₜ[k] y))) hTensor₀)
  have h₁₀ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=read₁ z₁ :=
    (nativeKellerMixedBarExteriorTotalInsideAA_pair_read21 F a b n i A₁ B₁ o A Y y).trans
      (congrArg (fun t : nativeHochTensor31 L B₁.target =>
        nativeKellerMixedBarExteriorTotalRead21 F a b N V₁.target j r (o ⊗ₜ[k] ((t ⊗ₜ[k] Y) ⊗ₜ[k] y))) hTensor₁)
  have h₁ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=read₀ z₁' :=
    h₁₀.trans (nativeKellerMixedBarExteriorAHeadScalarRead_mergeDegree21 F a b I N j r α eqD o W Y y x₀ v)
  have hSign : z₀+z₁'=0 :=
    nativeKellerMixedPureAATouch_signedAssoc21 F 0 p q s x₀ x₁ x₂
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀ (f₀.linear w)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=0
  calc
    _ = read₀ z₀+read₀ z₁' := congrArg₂ (fun q v => q+v) h₀ h₁
    _ = read₀ (z₀+z₁') := (map_add read₀ _ _).symm
    _ = _ := (congrArg read₀ hSign).trans (map_zero read₀)

#print axioms nativeKellerMixedBarExteriorTotalInsideAATouch_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
