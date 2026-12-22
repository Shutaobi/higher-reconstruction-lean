import HigherReconstruction.DiagonalKellerNativeGraphMixedBarPureBBTouchSignedAssoc21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureBBHeadRead21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureBPairRank21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The first two touching B/B merges in the actual nested exterior
Total roster. All other slots remain fixed, and the two occurrences
are resolved on each of their own native successor indices. No
identification of equally valued list entries or of different
bracketed degrees is made without the native associator transport. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalD2_BBHeadTouch_cross21
    {n : ℤ} {c a₁ : S} {b₀ b₁ b₂ b₃ b₄ : T}
    (v : NativeHochShape31 S c a₁) (u : NativeHochShape31 T b₀ b₁) (j m p q s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₄,v,m,
      .cons (z:=b₄) p (.cons (z:=b₃) q (.cons (z:=b₂) s u))⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    let S₁ := NativeHochShape31.cons (z:=b₂) s u
    let S₂ := NativeHochShape31.cons (z:=b₃) q S₁
    let S₃ := NativeHochShape31.cons (z:=b₄) p S₂
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₄,v,m,S₃⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let d := nativeHochDeg31 v+m
    let site₀ : NativeKellerSidePairSite21 I.bSuffix :=
      NativeKellerSidePairSite21.head (a₁:=b₃) (a₂:=b₄) S₁ p q
    let site₁ : NativeKellerSidePairSite21 I.bSuffix :=
      NativeKellerSidePairSite21.tail (z:=b₄) p
        (NativeKellerSidePairSite21.head (a₁:=b₂) (a₂:=b₃) u q s)
    let B₀ := nativeKellerSidePairFace21 M site₀ d
    let B₁ := nativeKellerSidePairFace21 M site₁ d
    let next₀ : NativeKellerSidePairSite21 B₀.target :=
      NativeKellerSidePairSite21.head (a₁:=b₂) (a₂:=b₄) u (p+q) s
    let next₁ : NativeKellerSidePairSite21 B₁.target :=
      NativeKellerSidePairSite21.head (a₁:=b₃) (a₂:=b₄) u p (q+s)
    let C₀ := nativeKellerSidePairFace21 M next₀ d
    let C₁ := nativeKellerSidePairFace21 M next₁ d
    let U₀ := nativeKellerMixedInternalFaceFromB21 F I B₀
    let U₁ := nativeKellerMixedInternalFaceFromB21 F I B₁
    let V₀ := nativeKellerMixedInternalFaceFromB21 F U₀.target C₀
    let V₁ := nativeKellerMixedInternalFaceFromB21 F U₁.target C₁
    let f₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U₀
    let f₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U₁
    let g₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₀.target V₀
    let g₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₁.target V₁
    let pos {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      (nativeKellerMixedBarExteriorTotalBeforePureB21 F a b N z).length
    (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[pos i+1]?=some f₀ ∧
      (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[pos i+3]?=some f₁ ∧
      (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₀.target)[pos f₀.target+1]?=some g₀ ∧
      (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₁.target)[pos f₁.target+1]?=some g₁ ∧
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀).comp f₀.linear+
        (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁).comp f₁.linear=0 := by
  intro S₁ S₂ S₃ I i d site₀ site₁ B₀ B₁ next₀ next₁ C₀ C₁ U₀ U₁ V₀ V₁ f₀ f₁ g₀ g₁ pos
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact nativeKellerMixedBarExteriorTotalFaces_BpairAt21 F a b n i 0 site₀ rfl
  · exact nativeKellerMixedBarExteriorTotalFaces_BpairAt21 F a b n i 1 site₁ rfl
  · exact nativeKellerMixedBarExteriorTotalFaces_BpairAt21 F a b (n+1) f₀.target 0 next₀ rfl
  · exact nativeKellerMixedBarExteriorTotalFaces_BpairAt21 F a b (n+1) f₁.target 0 next₁ rfl
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o va z vb y w
  let x₀ : (M.hom b₃ b₄).X p := vb.1
  let x₁ : (M.hom b₂ b₃).X q := vb.2.1
  let x₂ : (M.hom b₁ b₂).X s := vb.2.2.1
  let rest : nativeHochTuple31 M u := vb.2.2.2
  let W := nativeHochPureTensor31 (L:=M) u rest
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix va
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix vb
  let α := d+(p-1)
  let β := d+(p-1)+(q-1)
  let β' := d+(p+q-1)
  let D := (p+q)+s
  let D' := p+(q+s)
  let eqD : D'=D := (add_assoc p q s).symm
  let h := twist α (M.m (a:=b₂) (b:=b₃) (c:=b₄) (rfl : p+q=p+q) x₀ x₁)
  let k₁ := twist β (M.m (a:=b₁) (b:=b₂) (c:=b₃) (rfl : q+s=q+s) x₁ x₂)
  let z₀ := twist β' (M.m (a:=b₁) (b:=b₂) (c:=b₄) (rfl : (p+q)+s=(p+q)+s) h x₂)
  let z₁ := twist α (M.m (a:=b₁) (b:=b₃) (c:=b₄) (rfl : p+(q+s)=p+(q+s)) x₀ k₁)
  let z₁' := twist α (M.m (a:=b₁) (b:=b₃) (c:=b₄) eqD x₀ k₁)
  have hTensor₀ : C₀.linear (B₀.linear B)=z₀ ⊗ₜ[k] W :=
    (congrArg C₀.linear (nativeKellerSidePairFace_pure21 M site₀ d vb)).trans
      (nativeKellerSidePairFace_pure21 M next₀ d (nativeKellerSidePairTuples21 M site₀ d vb))
  have hTensor₁ : C₁.linear (B₁.linear B)=z₁ ⊗ₜ[k] W :=
    (congrArg C₁.linear (nativeKellerSidePairFace_pure21 M site₁ d vb)).trans
      (nativeKellerSidePairFace_pure21 M next₁ d (nativeKellerSidePairTuples21 M site₁ d vb))
  let N := (n+1)+1
  let read₀ := nativeKellerMixedBarExteriorBHeadScalarRead21 F a b v u N j m r D o A z W y
  let read₁ := nativeKellerMixedBarExteriorBHeadScalarRead21 F a b v u N j m r D' o A z W y
  have h₀ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀ (f₀.linear w)=read₀ z₀ :=
    (nativeKellerMixedBarExteriorTotalInsideBB_pair_read21 F a b n i B₀ C₀ o A z B y).trans
      (congrArg (fun t : nativeHochTensor31 M C₀.target =>
        nativeKellerMixedBarExteriorTotalRead21 F a b N V₀.target j r
          (o ⊗ₜ[k] ((A ⊗ₜ[k] (z ⊗ₜ[k] t)) ⊗ₜ[k] y))) hTensor₀)
  have h₁₀ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=read₁ z₁ :=
    (nativeKellerMixedBarExteriorTotalInsideBB_pair_read21 F a b n i B₁ C₁ o A z B y).trans
      (congrArg (fun t : nativeHochTensor31 M C₁.target =>
        nativeKellerMixedBarExteriorTotalRead21 F a b N V₁.target j r
          (o ⊗ₜ[k] ((A ⊗ₜ[k] (z ⊗ₜ[k] t)) ⊗ₜ[k] y))) hTensor₁)
  have h₁ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=read₀ z₁' :=
    h₁₀.trans (nativeKellerMixedBarExteriorBHeadScalarRead_mergeDegree21 F a b v u N j m r α eqD o A z W y x₀ k₁)
  have hSign : z₀+z₁'=0 := nativeKellerMixedPureBBTouch_signedAssoc21 F d p q s x₀ x₁ x₂
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀ (f₀.linear w)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=0
  calc
    _ = read₀ z₀+read₀ z₁' := congrArg₂ (fun q v => q+v) h₀ h₁
    _ = read₀ (z₀+z₁') := (map_add read₀ _ _).symm
    _ = 0 := (congrArg read₀ hSign).trans (map_zero read₀)

#print axioms nativeKellerMixedBarExteriorTotalD2_BBHeadTouch_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
