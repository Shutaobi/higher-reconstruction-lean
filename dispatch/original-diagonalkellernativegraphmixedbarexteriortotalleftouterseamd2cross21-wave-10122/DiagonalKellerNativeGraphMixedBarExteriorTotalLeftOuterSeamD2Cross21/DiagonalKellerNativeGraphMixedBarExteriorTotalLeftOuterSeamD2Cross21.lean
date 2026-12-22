import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The original A/P_F seam at the end of a nonempty tail commutes
with deletion of its first A head, up to the true suspended sign.
The final letter and P_F action are unchanged. On a one-head word
a seam exists, but removing either the seam or the head leaves no
A letter for the other operation. The native face lists are retained. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftSeam_outerTwistApply21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem totalLeftSeam_signedOuterPure21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (o : (L.hom a₂ a).X j) (h : (L.hom a₁ a₂).X p)
    (A : nativeHochTensor31 L I.aPrefix)
    (Z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
      (o ⊗ₜ[k] (((h ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y)) =
      twist j (L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o h) ⊗ₜ[k]
        ((A ⊗ₜ[k] Z) ⊗ₜ[k] y) := by
  let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let x := o ⊗ₜ[k] (((h ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y)
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o h
  let pack := (TensorProduct.mk k ((L.hom a₁ a).X (j+p))
    (NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r)).flip ((A ⊗ₜ[k] Z) ⊗ₜ[k] y)
  change (twist j f) x=pack (twist j μ)
  exact (totalLeftSeam_outerTwistApply21 j f x).trans
    ((congrArg (twist j) (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂)
      I r (rfl : j+p=j+p) o h A Z y)).trans (twist_map pack j μ).symm)

theorem nativeKellerMixedBarExteriorTotalLeftOuterSeam_cross21 {n : ℤ}
    {a₀ a₁ a₂ a₃ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p q m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ p
        (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) q (.nil a₀)),m,vB⟩ :
          NativeGraphKellerIndex21 b₀ a₂)) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₂ :=
      ⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) q (.nil a₀)),m,vB⟩
    let K := nativeGraphKellerIndexPrepend21 a₃ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₃,K,j,r,e⟩
    let U := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB q m
    let V := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) (.cons (z:=a₃) p vA) vB q m
    let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₃) I j p r e
    let fS := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fOS := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fO.target U
    let fSO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₃) U.target j p r fS.target.total
    nativeKellerMixedLeftSeamFaces21 F I=[U] ∧ nativeKellerMixedLeftSeamFaces21 F K=[V] ∧
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOS).comp fO.linear+
        (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fSO).comp fS.linear=0 := by
  intro I K i U V fO fS fOS fSO
  refine ⟨nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₀) vA vB q m,
    nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₀) (.cons (z:=a₃) p vA) vB q m, ?_⟩
  let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,q+m,vB⟩
  let p₀ := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₃) I r (rfl : j+p=j+p)
  let p₁ := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₃) J r (rfl : j+p=j+p)
  let d₀ := nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA vB (j+p) q m r
  let d₁ := nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) (.cons (z:=a₃) p vA) vB j q m r
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  rcases aT with ⟨h,tA⟩
  let vLast := NativeHochShape31.cons (z:=a₁) q (.nil a₀)
  obtain ⟨v,tl,hTl⟩ := nativeKellerOriginalTupleAppend_exists21 L vA vLast tA
  rcases tl with ⟨g,seed⟩
  cases seed
  subst tA
  let A₀ := nativeHochPureTensor31 (L:=L) I.aPrefix (nativeHochTupleAppend31 vA vLast v (g,PUnit.unit))
  let A := nativeHochPureTensor31 (L:=L) vA v
  let B := nativeHochPureTensor31 (L:=M) vB bT
  let μ := twist j (L.m (a:=a₂) (b:=a₃) (c:=a) (rfl : j+p=j+p) o h)
  let z' := -M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
    (rfl : q+m=q+m) (F.push a₀ a₁ q g) z
  let α := j+nativeHochDeg31 (.cons (z:=a₃) p vA)
  let β := (j+p)+nativeHochDeg31 vA
  let pack := nativeKellerMixedBarExteriorMiddleAt21 F a b J (j+p) r μ A B y
  have hOS : d₀ (p₀ x)=pack (twist β z') :=
    (congrArg d₀ (totalLeftSeam_signedOuterPure21 F a b (a₂:=a₃) I j p r o h A₀ (z ⊗ₜ[k] B) y)).trans
      (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b (a₀:=a₀) vA vB (j+p) q m r μ v g z B y)
  have hSO : p₁ (d₁ x)=pack (twist α z') :=
    (congrArg p₁ (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b (a₀:=a₀)
      (.cons (z:=a₃) p vA) vB j q m r o (h,v) g z B y)).trans
      (totalLeftSeam_signedOuterPure21 F a b (a₂:=a₃) J j p r o h A (twist α z' ⊗ₜ[k] B) y)
  have ePhase : β=α+1 := by
    change (j+p)+nativeHochDeg31 vA=(j+(p-1+nativeHochDeg31 vA))+1
    omega
  have hPhase : twist β z'= -(twist α z') := by
    calc
      _ = twist (α+1) z' := congrArg (fun i : ℤ => twist i z') ePhase
      _ = _ := by rw [twist_succ]
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fSO.target
  let read := put.comp pack
  change put (d₀ (p₀ x))+put (p₁ (d₁ x))=0
  calc
    _ = read (twist β z')+read (twist α z') :=
      congrArg₂ (fun z w => z+w) (congrArg put hOS) (congrArg put hSO)
    _ = read (-(twist α z'))+read (twist α z') := congrArg (fun z => read z+read (twist α z')) hPhase
    _ = -(read (twist α z'))+read (twist α z') :=
      congrArg (fun z => z+read (twist α z')) (map_neg read (twist α z'))
    _ = _ := neg_add_cancel _

theorem nativeKellerMixedBarExteriorTotalLeftOuterSeam_oneHead21 {n : ℤ}
    {a₁ a₂ : S} {b₀ b₁ : T} (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₂ p (⟨a₁,b₁,.nil a₁,m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₁)) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a₁,b₁,.nil a₁,m,vB⟩
    let K := nativeGraphKellerIndexPrepend21 a₂ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,K,j,r,e⟩
    let V := nativeKellerMixedLeftSeamFace21 F (a₀:=a₁) (.nil a₂) vB p m
    let fS := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
    nativeKellerMixedLeftSeamFaces21 F K=[V] ∧
      nativeKellerMixedLeftSeamFaces21 F fO.target.inner=[] ∧
      nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) fS.target=[] := by
  intro I K i V fS fO
  exact ⟨nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₁) (.nil a₂) vB p m,rfl,rfl⟩

#print axioms nativeKellerMixedBarExteriorTotalLeftOuterSeam_cross21
#print axioms nativeKellerMixedBarExteriorTotalLeftOuterSeam_oneHead21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
