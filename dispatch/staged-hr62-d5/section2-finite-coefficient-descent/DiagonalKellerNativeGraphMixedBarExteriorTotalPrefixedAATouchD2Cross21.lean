import HigherReconstruction.DiagonalKellerNativeHochBarSidePrefixedTouchingSuccessors21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorPrefixedAATouchPaths21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureAANumberedRead21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The touching internal A/A horizontal terms at any given original
prefix of a three-letter A segment. The two first and second faces
are the actual numbered occurrences in the original nested list.
No assertion is made about other positions in D². -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalD2_prefixedAATouch_cross21
    {n : ℤ} {b₀ : T} {a₀ a₁ a₂ a₃ a₄ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (v : NativeHochShape31 S a₃ a₄)
    (j p q s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨I.cutA,I.cutB,nativeHochShapeAppend31 v
        (.cons (z:=a₃) p (.cons (z:=a₂) q (.cons (z:=a₁) s I.aPrefix))),
        I.middleDegree,I.bSuffix⟩ : NativeGraphKellerIndex21 b₀ a₄) j r=n) :
    let S₁ := NativeHochShape31.cons (z:=a₁) s I.aPrefix
    let S₂ := NativeHochShape31.cons (z:=a₂) q S₁
    let S₃ := NativeHochShape31.cons (z:=a₃) p S₂
    let J : NativeGraphKellerIndex21 b₀ a₄ :=
      ⟨I.cutA,I.cutB,nativeHochShapeAppend31 v S₃,I.middleDegree,I.bSuffix⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₄,J,j,r,e⟩
    let h := nativeHochLength31 v
    let H₀ : NativeKellerSidePairSite21 S₃ := .head S₁ p q
    let H₁ : NativeKellerSidePairSite21 S₃ := .tail p (.head I.aPrefix q s)
    let A₀ := nativeKellerSidePairUnderPrefix21 v H₀
    let A₁ := nativeKellerSidePairUnderPrefix21 v H₁
    let a₀' := nativeKellerSidePairFace21 L A₀ 0
    let a₁' := nativeKellerSidePairFace21 L A₁ 0
    let U₀ := nativeKellerMixedInternalFaceFromA21 F J a₀'
    let U₁ := nativeKellerMixedInternalFaceFromA21 F J a₁'
    let f₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U₀
    let f₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U₁
    let lo {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      (nativeKellerMixedBarExteriorTotalLeftD21 F a b N z ::
        nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b N z).length
    ∃ (B₀ : NativeKellerSidePairSite21 a₀'.target) (B₁ : NativeKellerSidePairSite21 a₁'.target),
      let b₀' := nativeKellerSidePairFace21 L B₀ 0
      let b₁' := nativeKellerSidePairFace21 L B₁ 0
      let V₀ := nativeKellerMixedInternalFaceFromA21 F U₀.target b₀'
      let V₁ := nativeKellerMixedInternalFaceFromA21 F U₁.target b₁'
      let g₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₀.target V₀
      let g₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₁.target V₁
      (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[lo i+(2*h+1)]?=some f₀ ∧
      (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[lo i+(2*(h+1)+1)]?=some f₁ ∧
      (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₀.target)[lo f₀.target+(2*h+1)]?=some g₀ ∧
      (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₁.target)[lo f₁.target+(2*h+1)]?=some g₁ ∧
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀).comp f₀.linear+
        (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁).comp f₁.linear=0 := by
  intro S₁ S₂ S₃ J i h H₀ H₁ A₀ A₁ a₀' a₁' U₀ U₁ f₀ f₁ lo
  obtain ⟨B₀,B₁,h₀,h₁,k₀,k₁⟩ :=
    nativeKellerSidePairSites_prefixedTouching_successors21 L v I.aPrefix 0 p q s
  let b₀' := nativeKellerSidePairFace21 L B₀ 0
  let b₁' := nativeKellerSidePairFace21 L B₁ 0
  let V₀ := nativeKellerMixedInternalFaceFromA21 F U₀.target b₀'
  let V₁ := nativeKellerMixedInternalFaceFromA21 F U₁.target b₁'
  let g₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₀.target V₀
  let g₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₁.target V₁
  have o₀ : (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[lo i+(2*h+1)]?=some f₀ :=
    nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b n i h A₀ h₀
  have o₁ : (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[lo i+(2*(h+1)+1)]?=some f₁ :=
    nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b n i (h+1) A₁ h₁
  have p₀ : (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₀.target)[lo f₀.target+(2*h+1)]?=some g₀ :=
    nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b (n+1) f₀.target h B₀ k₀
  have p₁ : (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₁.target)[lo f₁.target+(2*h+1)]?=some g₁ :=
    nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b (n+1) f₁.target h B₁ k₁
  refine ⟨B₀,B₁,o₀,o₁,p₀,p₁,?_⟩
  change (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀).comp f₀.linear+
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁).comp f₁.linear=0
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o av z bv y w
  obtain ⟨pv,sv,hv⟩ := nativeKellerOriginalTupleAppend_exists21 L v S₃ av
  rcases sv with ⟨x₀,x₁,x₂,tail⟩
  subst av
  let Y := z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix bv
  let src := nativeHochTupleAppend31 (L:=L) v S₃ pv (x₀,(x₁,(x₂,tail)))
  have read₀ := (nativeKellerMixedBarExteriorTotalD2_pureAAPairLookup_read21 F a b n i h h A₀ B₀ h₀ k₀ o src Y y).2.2
  have read₁ := (nativeKellerMixedBarExteriorTotalD2_pureAAPairLookup_read21 F a b n i (h+1) h A₁ B₁ h₁ k₁ o src Y y).2.2
  obtain ⟨z₀,z₁,path₀,path₁,hz⟩ :=
    nativeKellerMixedBarExteriorPrefixedAATouch_paths_cancel21 F a b I v n j r 0 p q s o pv tail Y y x₀ x₁ x₂
  have hv₀ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀ (f₀.linear w)=z₀ :=
    Option.some.inj (read₀.symm.trans path₀)
  have hv₁ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=z₁ :=
    Option.some.inj (read₁.symm.trans path₁)
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₀ (f₀.linear w)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g₁ (f₁.linear w)=0
  exact (congrArg₂ (fun z w => z+w) hv₀ hv₁).trans hz

#print axioms nativeKellerMixedBarExteriorTotalD2_prefixedAATouch_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
