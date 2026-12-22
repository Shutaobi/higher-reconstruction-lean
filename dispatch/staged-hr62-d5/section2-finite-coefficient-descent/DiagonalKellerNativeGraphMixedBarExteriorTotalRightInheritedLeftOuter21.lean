import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The original exterior-left product crosses the signed right
extra. The two unsigned operations touch opposite ends of the
actual tensor. The left outer phase is the same, whereas after
the old exterior product the true right-extra phase is one larger. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightLeftOuter_rawExtra_pure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (v : nativeHochTuple31 M I.bSuffix) (e : (M.hom b b₀).X r) :
    let W := NativeHochShape31.cons (z:=b₀) r (.nil b)
    let B := nativeHochPureTensor31 (L:=M) I.bSuffix v
    let B' := nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 I.bSuffix W)
      (nativeHochTupleAppend31 I.bSuffix W v (e,PUnit.unit))
    nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] e)) =
      o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] B')) ⊗ₜ[k] M.id b) := by
  intro W B B'
  let E := nativeKellerMixedLastBSplit21 F I b r
  let X := x ⊗ₜ[k] (z ⊗ₜ[k] B)
  let X' := x ⊗ₜ[k] (z ⊗ₜ[k] B')
  have h : E.symm (X ⊗ₜ[k] e)=X' :=
    (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I x z v e).symm).trans (E.symm_apply_apply _)
  exact (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j r o X e).trans
    (congrArg (fun y => o ⊗ₜ[k] (y ⊗ₜ[k] M.id b)) h)

private theorem totalRightLeftOuter_raw21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let I' := nativeKellerMixedAppendLastB21 I b r
    let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b J j r
    let s' := nativeKellerMixedBarExteriorRightRawExtra21 F a b I (j+p) r
    let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
    let g := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I' 0 (rfl : j+p=j+p)
    g.comp s=s'.comp f := by
  intro J I' s s' f g
  let n := nativeKellerMixedBarExteriorDegree21 J j r
  let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,J,j,r,rfl⟩
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o ax z v e q
  rcases ax with ⟨u,x⟩
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix x
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix v
  let W := NativeHochShape31.cons (z:=b₀) r (.nil b)
  let B' := nativeHochPureTensor31 (L:=M) I'.bSuffix
    (nativeHochTupleAppend31 I.bSuffix W v (e,PUnit.unit))
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o u
  let out : NativeKellerMixedBarExteriorCell21 F a b I' (j+p) 0 :=
    μ ⊗ₜ[k] ((A ⊗ₜ[k] (z ⊗ₜ[k] B')) ⊗ₜ[k] M.id b)
  have h₁ : g (s q)=out :=
    (congrArg g (totalRightLeftOuter_rawExtra_pure21 F a b J j r o (u ⊗ₜ[k] A) z v e)).trans
      (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I' 0
        (rfl : j+p=j+p) o u A (z ⊗ₜ[k] B') (M.id b))
  have h₀ : s' (f q)=out :=
    (congrArg s' (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r
      (rfl : j+p=j+p) o u A (z ⊗ₜ[k] B) e)).trans
      (totalRightLeftOuter_rawExtra_pure21 F a b I (j+p) r μ A z v e)
  exact h₁.trans h₀.symm

private theorem totalRightLeftOuter_signedComp21 {X : Type*} {X' : Type*} {Y : Type*} {Y' : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
    [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
    (j σ : ℤ) (s : X →ₗ[k] X') (s' : Y →ₗ[k] Y') (f : X →ₗ[k] Y) (g : X' →ₗ[k] Y')
    (h : g.comp s=s'.comp f) (x : X) :
    (twist j g) (-((twist σ s) x)) =
      -((-twist (σ+1) s') ((twist j f) x)) := by
  have hx : g (s x)=s' (f x) := LinearMap.congr_fun h x
  rw [twist_succ]
  by_cases hj : j%2=0 <;> by_cases hs : σ%2=0 <;> simp [twist,hj,hs,hx]

private theorem totalRightLeftOuter_signed21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let I' := nativeKellerMixedAppendLastB21 I b r
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b J j r
    let s' := nativeKellerMixedBarExteriorRightExtra21 F a b I (j+p) r
    let f := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
    let g := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I' 0 (rfl : j+p=j+p)
    g (s x)= -(s' (f x)) := by
  intro J I' s s' f g
  let σ := j+nativeGraphKellerCellOutDegree21 J 0
  let u := nativeKellerMixedBarExteriorRightRawExtra21 F a b J j r
  let u' := nativeKellerMixedBarExteriorRightRawExtra21 F a b I (j+p) r
  let f₀ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let f₁ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I' 0 (rfl : j+p=j+p)
  have hσ : σ+1=(j+p)+nativeGraphKellerCellOutDegree21 I 0 := by
    change (j+(((p-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0))+1 =
      (j+p)+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)
    omega
  exact (totalRightLeftOuter_signedComp21 j σ u u' f₀ f₁
    (totalRightLeftOuter_raw21 F a b (a₂:=a₂) I j p r) x).trans
    (congrArg (fun d : ℤ => -((-twist d u') (f x))) hσ)

private theorem totalRightLeftOuter_prepend21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r) :
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,nativeGraphKellerIndexPrepend21 a₂ p I,j,r,e⟩
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner j r
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).map evalBefore).sum=0 := by
  intro i iH s evalAfter evalBefore
  let I' := nativeKellerMixedAppendLastB21 I b r
  let f₀ := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
  let f₁ := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I' j p 0 iH.total
  have hOld : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i=[f₀] :=
    nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I j p r e
  have hNew : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH=[f₁] :=
    nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I' j p 0 iH.total
  have hPair : evalAfter f₁+evalBefore f₀=0 := by
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b n I' (j+p) 0
    let y := nativeKellerMixedBarExteriorRightExtra21 F a b I (j+p) r (f₀.linear x)
    have hx : f₁.linear (s x)= -y := totalRightLeftOuter_signed21 F a b (a₂:=a₂) I j p r x
    change read (f₁.linear (s x))+read y=0
    calc
      _ = read (-y)+read y := congrArg (fun z => read z+read y) hx
      _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
      _ = _ := neg_add_cancel _
  rw [hNew,hOld]
  change (evalAfter f₁+0)+(evalBefore f₀+0)=0
  simpa only [add_zero] using hPair

theorem nativeKellerMixedBarExteriorTotalRightInheritedLeftOuter_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).map evalBefore).sum=0 := by
  rcases i with ⟨b₀,a₂,⟨c,d,v,m,u⟩,j,r,e⟩
  cases v with
  | nil =>
    change (0 : NativeKellerMixedBarExteriorTotal21 F a b n)+0=0
    exact add_zero 0
  | @cons a₁ a₂ p v =>
    exact totalRightLeftOuter_prepend21 F a b (a₂:=a₂) (⟨c,d,v,m,u⟩ : NativeGraphKellerIndex21 b₀ a₁) j p r e x

#print axioms nativeKellerMixedBarExteriorTotalRightInheritedLeftOuter_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
