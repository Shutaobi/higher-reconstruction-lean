import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalOneFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugmentFaceSum21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightOneHorizontalAug21

/-! Actual one-letter augmentation chain equations. In either ordered
roster the four unary terms retain the singleton and have augmentation
zero. The two original horizontal terms cancel with their actual sign
and total degree, independently in the A and B cases. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalOneAug_sixValueZero21 {W : Type*} [AddMonoid W]
    (a b c d u v : W) (ha : a=0) (hb : b=0) (hc : c=0) (hd : d=0) (hv : u+v=0) :
    [a,u,b,v,c,d].sum=0 ∧ [a,b,u,c,v,d].sum=0 := by
  constructor <;> simp only [List.sum_cons,List.sum_nil,ha,hb,hc,hd,hv,zero_add,add_zero]

theorem nativeKellerMixedBarExteriorTotalAugmentD_leftOne_pure21 {n : ℤ}
    (c a₁ : S) (d : T) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₁ p (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c)) j r=n)
    (o : (L.hom a₁ a).X j) (g : (L.hom c a₁).X p)
    (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    let I : NativeGraphKellerIndex21 d c := ⟨c,d,.nil c,m,.nil d⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨d,a₁,nativeGraphKellerIndexPrepend21 a₁ p I,j,r,e⟩
    let α := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
    let β := nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit
    let t₀ : NativeKellerMixedBarGradedExteriorCell21 F a b n i :=
      o ⊗ₜ[k] (((g ⊗ₜ[k] α) ⊗ₜ[k] (x ⊗ₜ[k] β)) ⊗ₜ[k] y)
    let t₁ := nativeKellerMixedBarExteriorTotalPut21 F a b n i t₀
    nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n t₁) =
      (M.hom b (F.obj a)).d n (nativeKellerMixedBarExteriorTotalAugment21 F a b n t₁) := by
  intro I i α β t₀ t₁
  let val := nativeKellerMixedBarExteriorTotalAugmentFaceValue21 F a b (n:=n) (i:=i) t₀
  let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
  let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
  let fM := inside (nativeKellerMixedInternalFaceMiddleD21 F i.inner)
  let fU := inside (nativeKellerMixedInternalFaceFromA21 F i.inner (nativeKellerBarSideUnaryHead21 L (.nil c) 0 p))
  let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b I j p r e
  let fS := inside (nativeKellerMixedLeftSeamFace21 F (a₀:=c) (.nil a₁) (.nil d) p m)
  let fs : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) := [fL,fO,fU,fS,fM,fR]
  have one : (0 : ℕ)<1 := by decide
  have hL : val fL=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fL one
  have hR : val fR=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fR one
  have hM : val fM=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fM one
  have hU : val fU=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fU one
  have hHor : val fO+val fS=0 :=
    nativeKellerMixedBarExteriorTotalAugmentFaceValue_pair21 F a b (n:=n) (i:=i) t₀ fO fS
      (nativeKellerMixedBarExteriorTotalLeftOneHorizontalAug21 F a b c a₁ d j p m r e o g x y)
  have hRoster : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=fs :=
    nativeKellerMixedBarExteriorTotalFaces_leftOne21 F a b c a₁ d j p m r e
  have hSum : (fs.map val).sum=0 :=
    (totalOneAug_sixValueZero21 (val fL) (val fU) (val fM) (val fR) (val fO) (val fS)
      hL hU hM hR hHor).1
  exact nativeKellerMixedBarExteriorTotalAugmentD_ofPositiveFaceSum21 F a b n i t₀ one fs hRoster hSum

theorem nativeKellerMixedBarExteriorTotalAugmentD_rightOne_pure21 {n : ℤ}
    (c : S) (d b₀ : T) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeKellerMixedAppendLastB21 (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c) b₀ p) j r=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m)
    (g : (M.hom b₀ d).X p) (y : (M.hom b b₀).X r) :
    let I : NativeGraphKellerIndex21 d c := ⟨c,d,.nil c,m,.nil d⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,c,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩
    let α := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
    let β := nativeHochPureTensor31 (L:=M) (.nil b₀) PUnit.unit
    let t₀ : NativeKellerMixedBarGradedExteriorCell21 F a b n i :=
      o ⊗ₜ[k] ((α ⊗ₜ[k] (x ⊗ₜ[k] (g ⊗ₜ[k] β))) ⊗ₜ[k] y)
    let t₁ := nativeKellerMixedBarExteriorTotalPut21 F a b n i t₀
    nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n t₁) =
      (M.hom b (F.obj a)).d n (nativeKellerMixedBarExteriorTotalAugment21 F a b n t₁) := by
  intro I i α β t₀ t₁
  let val := nativeKellerMixedBarExteriorTotalAugmentFaceValue21 F a b (n:=n) (i:=i) t₀
  let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
  let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
  let fM := inside (nativeKellerMixedInternalFaceMiddleD21 F i.inner)
  let fU := inside (nativeKellerMixedInternalFaceFromB21 F i.inner
    (nativeKellerBarSideUnaryHead21 M (.nil b₀) (nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree) p))
  let fO := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e
  let fS := inside (nativeKellerMixedRightSeamFace21 F (b₂:=d) (.nil c) (.nil b₀) m p)
  let fs : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) := [fL,fM,fS,fU,fO,fR]
  have one : (0 : ℕ)<1 := by decide
  have hL : val fL=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fL one
  have hR : val fR=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fR one
  have hM : val fM=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fM one
  have hU : val fU=0 := nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 F a b (n:=n) (i:=i) t₀ fU one
  have hHor : val fS+val fO=0 :=
    nativeKellerMixedBarExteriorTotalAugmentFaceValue_pair21 F a b (n:=n) (i:=i) t₀ fS fO
      (nativeKellerMixedBarExteriorTotalRightOneHorizontalAug21 F a b c d b₀ j m p r e o x g y)
  have hRoster : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=fs :=
    nativeKellerMixedBarExteriorTotalFaces_rightOne21 F a b c d b₀ j m p r e
  have hSum : (fs.map val).sum=0 :=
    (totalOneAug_sixValueZero21 (val fL) (val fM) (val fU) (val fR) (val fS) (val fO)
      hL hM hU hR hHor).2
  exact nativeKellerMixedBarExteriorTotalAugmentD_ofPositiveFaceSum21 F a b n i t₀ one fs hRoster hSum

#print axioms nativeKellerMixedBarExteriorTotalAugmentD_leftOne_pure21
#print axioms nativeKellerMixedBarExteriorTotalAugmentD_rightOne_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
