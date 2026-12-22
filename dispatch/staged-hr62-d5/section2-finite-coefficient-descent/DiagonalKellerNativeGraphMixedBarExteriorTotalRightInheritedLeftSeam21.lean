import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The actual A/P_F seam under the original signed right extra.
It keeps the original last A action while appending the unrelated
last B letter. The right-extra phase changes once, by the genuine
degree rise of the original left seam. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightLeftSeam_rawExtra_pure21 {b₀ : T} {a₁ : S}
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

private theorem totalRightLeftSeam_raw21 {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ) :
    let A := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let B := nativeHochShapeAppend31 vB (.cons (z:=b₀) r (.nil b))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,A,m,vB⟩
    let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,p+m,vB⟩
    let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
    let s' := nativeKellerMixedBarExteriorRightRawExtra21 F a b J j r
    let f := nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA vB j p m r
    let g := nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA B j p m 0
    g.comp s=s'.comp f := by
  intro A B I J s s' f g
  let n := nativeKellerMixedBarExteriorDegree21 I j r
  let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,rfl⟩
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o av z bv y q
  let last := NativeHochShape31.cons (z:=a₁) p (.nil a₀)
  obtain ⟨u,w,hw⟩ := nativeKellerOriginalTupleAppend_exists21 L vA last av
  rcases w with ⟨ℓ,unit⟩
  cases unit
  subst av
  let X := nativeHochPureTensor31 (L:=L) vA u
  let X' := nativeHochPureTensor31 (L:=L) A (nativeHochTupleAppend31 vA last u (ℓ,PUnit.unit))
  let Y := nativeHochPureTensor31 (L:=M) vB bv
  let V := NativeHochShape31.cons (z:=b₀) r (.nil b)
  let Y' := nativeHochPureTensor31 (L:=M) B (nativeHochTupleAppend31 vB V bv (y,PUnit.unit))
  let z' := twist (j+nativeHochDeg31 vA)
    (-M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push a₀ a₁ p ℓ) z)
  let out : NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 J b r) j 0 :=
    o ⊗ₜ[k] ((X ⊗ₜ[k] (z' ⊗ₜ[k] Y')) ⊗ₜ[k] M.id b)
  have h₁ : g (s q)=out :=
    (congrArg g (totalRightLeftSeam_rawExtra_pure21 F a b I j r o X' z bv y)).trans
      (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b vA B j p m 0 o u ℓ z Y' (M.id b))
  have h₀ : s' (f q)=out :=
    (congrArg s' (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b vA vB j p m r o u ℓ z Y y)).trans
      (totalRightLeftSeam_rawExtra_pure21 F a b J j r o X z' bv y)
  exact h₁.trans h₀.symm

private theorem totalRightLeftSeam_signedComp21 {X : Type*} {X' : Type*} {Y : Type*} {Y' : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
    [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
    (σ : ℤ) (s : X →ₗ[k] X') (s' : Y →ₗ[k] Y') (f : X →ₗ[k] Y) (g : X' →ₗ[k] Y')
    (h : g.comp s=s'.comp f) (x : X) :
    g (-((twist σ s) x)) = -((-twist (σ+1) s') (f x)) := by
  have hx : g (s x)=s' (f x) := LinearMap.congr_fun h x
  rw [twist_succ]
  by_cases hs : σ%2=0 <;> simp [twist,hs,hx]

private theorem totalRightLeftSeam_signed21 {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (x : NativeKellerMixedBarExteriorCell21 F a b
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r) :
    let A := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let B := nativeHochShapeAppend31 vB (.cons (z:=b₀) r (.nil b))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,A,m,vB⟩
    let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,p+m,vB⟩
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
    let s' := nativeKellerMixedBarExteriorRightExtra21 F a b J j r
    let f := nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA vB j p m r
    let g := nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA B j p m 0
    g (s x)= -(s' (f x)) := by
  intro A B I J s s' f g
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  let u := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let u' := nativeKellerMixedBarExteriorRightRawExtra21 F a b J j r
  have hRise : nativeGraphKellerCellOutDegree21 J 0=nativeGraphKellerCellOutDegree21 I 0+1 := by
    let K : NativeKellerMixedInternalFace21 F I := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m
    change nativeGraphKellerCellOutDegree21 K.target 0=nativeGraphKellerCellOutDegree21 I 0+1
    have h := K.degree_match 0
    unfold nativeGraphKellerCellOutDegree21 at h ⊢
    omega
  have hσ : σ+1=j+nativeGraphKellerCellOutDegree21 J 0 := by
    dsimp only [σ]
    omega
  exact (totalRightLeftSeam_signedComp21 σ u u' f g
    (totalRightLeftSeam_raw21 F a b (a₀:=a₀) vA vB j p m r) x).trans
    (congrArg (fun d : ℤ => -((-twist d u') (f x))) hσ)

theorem nativeKellerMixedBarExteriorTotalRightInheritedLeftSeam_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let insideH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (((nativeKellerMixedLeftSeamFaces21 F iH.inner).map insideH).map evalAfter).sum+
      (((nativeKellerMixedLeftSeamFaces21 F i.inner).map inside).map evalBefore).sum=0 := by
  rcases i with ⟨b₀,a₂,⟨c,b₁,vA,m,vB⟩,j,r,e⟩
  have last : NativeHochLastView21 c vA := nativeHochLastView21 vA
  cases last with
  | nil =>
    change (0 : NativeKellerMixedBarExteriorTotal21 F a b n)+0=0
    exact add_zero 0
  | last v p =>
    intro iH s inside insideH evalAfter evalBefore
    let U := nativeHochShapeAppend31 vB (.cons (z:=b₀) r (.nil b))
    let f := inside (nativeKellerMixedLeftSeamFace21 F (a₀:=c) v vB p m)
    let f' := insideH (nativeKellerMixedLeftSeamFace21 F (a₀:=c) v U p m)
    have hBefore : _ = [f] := congrArg (List.map inside)
      (nativeKellerMixedLeftSeamFaces_append21 F (a₀:=c) v vB p m)
    have hAfter : (nativeKellerMixedLeftSeamFaces21 F iH.inner).map insideH=[f'] :=
      congrArg (List.map insideH) (nativeKellerMixedLeftSeamFaces_append21 F (a₀:=c) v U p m)
    have hPair : evalAfter f'+evalBefore f=0 := by
      let J := f.target.inner
      let J' := nativeKellerMixedAppendLastB21 J b r
      let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' j 0
      let y := nativeKellerMixedBarExteriorRightExtra21 F a b J j r (f.linear x)
      have h : f'.linear (s x)= -y := totalRightLeftSeam_signed21 F a b (a₀:=c) v vB j p m r x
      change read (f'.linear (s x))+read y=0
      calc
        _ = read (-y)+read y := congrArg (fun z => read z+read y) h
        _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
        _ = _ := neg_add_cancel _
    rw [hAfter,hBefore]
    change (evalAfter f'+0)+(evalBefore f+0)=0
    simpa only [add_zero] using hPair

#print axioms nativeKellerMixedBarExteriorTotalRightInheritedLeftSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
