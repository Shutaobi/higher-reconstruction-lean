import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The actual two exterior multiplication paths in D² cancel
whenever both exterior products occur. A loses its first letter
and B its last, on the literal original graded cell. Nothing is
assumed about other horizontal faces or global D². -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalExteriorOuterCross_rightPure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (v : nativeHochTuple31 M I.bSuffix) (y : (M.hom b₀ b₁).X p) (e : (M.hom b b₀).X r) :
    let B := nativeHochPureTensor31 (L:=M) I.bSuffix v
    let V := NativeHochShape31.cons (z:=b₁) p (.nil b₀)
    let W := nativeHochShapeAppend31 I.bSuffix V
    let B' := nativeHochPureTensor31 (L:=M) W (nativeHochTupleAppend31 I.bSuffix V v (y,PUnit.unit))
    nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
      (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] B')) ⊗ₜ[k] e)) =
      o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) y e) := by
  intro B V W B'
  let E := nativeKellerMixedLastBSplit21 F I b₀ p
  let X := x ⊗ₜ[k] (z ⊗ₜ[k] B)
  let X' := x ⊗ₜ[k] (z ⊗ₜ[k] B')
  have hs : X'=E.symm (X ⊗ₜ[k] y) :=
    (E.symm_apply_apply X').symm.trans
      (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I x z v y))
  let raw := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
  exact (congrArg (fun q => raw (o ⊗ₜ[k] (q ⊗ₜ[k] e))) hs).trans
    (nativeKellerMixedBarExteriorRightRawOuter_split21 F a b I b₀ j (rfl : p+r=p+r) o X y e)

private theorem totalExteriorOuterCross_raw21 {b₁ b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j p q r : ℤ) :
    let A := nativeGraphKellerIndexPrepend21 a₂ p I
    let B := nativeKellerMixedAppendLastB21 I b₀ q
    let f₀ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) B r (rfl : j+p=j+p)
    let f₁ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I (q+r) (rfl : j+p=j+p)
    let g₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b A b₀ j (rfl : q+r=q+r)
    let g₁ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ (j+p) (rfl : q+r=q+r)
    f₁.comp g₀=g₁.comp f₀ := by
  intro A B f₀ f₁ g₀ g₁
  let J := nativeGraphKellerIndexPrepend21 a₂ p B
  let n := nativeKellerMixedBarExteriorDegree21 J j r
  let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,J,j,r,rfl⟩
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT e x
  rcases aT with ⟨u,aT⟩
  let V := NativeHochShape31.cons (z:=b₁) q (.nil b₀)
  obtain ⟨v,w,hw⟩ := nativeKellerOriginalTupleAppend_exists21 M I.bSuffix V bT
  rcases w with ⟨y,unit⟩
  cases unit
  subst bT
  let A₀ := nativeHochPureTensor31 (L:=L) I.aPrefix aT
  let B₀ := nativeHochPureTensor31 (L:=M) I.bSuffix v
  let B₁ := nativeHochPureTensor31 (L:=M) B.bSuffix (nativeHochTupleAppend31 I.bSuffix V v (y,PUnit.unit))
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o u
  let ν := M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : q+r=q+r) y e
  let out : NativeKellerMixedBarExteriorCell21 F a b I (j+p) (q+r) :=
    μ ⊗ₜ[k] ((A₀ ⊗ₜ[k] (z ⊗ₜ[k] B₀)) ⊗ₜ[k] ν)
  have hR : f₁ (g₀ x)=out :=
    (congrArg f₁ (totalExteriorOuterCross_rightPure21 F a b A b₀ j q r o (u ⊗ₜ[k] A₀) z v y e)).trans
      (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I (q+r)
        (rfl : j+p=j+p) o u A₀ (z ⊗ₜ[k] B₀) ν)
  have hL : g₁ (f₀ x)=out :=
    (congrArg g₁ (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) B r
        (rfl : j+p=j+p) o u A₀ (z ⊗ₜ[k] B₁) e)).trans
      (totalExteriorOuterCross_rightPure21 F a b I b₀ (j+p) q r μ A₀ z v y e)
  exact hR.trans hL.symm

private theorem totalExteriorOuterCross_signed21 {X Y Z W : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (j σ : ℤ) (f₀ : X →ₗ[k] Y) (f₁ : Z →ₗ[k] W) (g₀ : X →ₗ[k] Z) (g₁ : Y →ₗ[k] W)
    (h : f₁.comp g₀=g₁.comp f₀) (x : X) :
    (twist j f₁) ((-(twist σ g₀)) x)= -((-(twist (σ+1) g₁)) ((twist j f₀) x)) := by
  have hx : f₁ (g₀ x)=g₁ (f₀ x) := LinearMap.congr_fun h x
  rw [twist_succ]
  by_cases hj : j%2=0 <;> by_cases hs : σ%2=0 <;> simp [twist,hj,hs,hx]

theorem nativeKellerMixedBarExteriorTotalOuterProducts_cross21 {n : ℤ} {b₁ b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j p q r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₂ p (nativeKellerMixedAppendLastB21 I b₀ q)) j r=n) :
    let A := nativeGraphKellerIndexPrepend21 a₂ p I
    let B := nativeKellerMixedAppendLastB21 I b₀ q
    let fL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) B j p r e
    let fR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b A b₀ j q r e
    let fLR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ (j+p) q r fL.target.total
    let fRL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p (q+r) fR.target.total
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR).comp fL.linear+
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL).comp fR.linear=0 := by
  intro A B fL fR fLR fRL
  apply LinearMap.ext
  intro x
  let f₀ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) B r (rfl : j+p=j+p)
  let f₁ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I (q+r) (rfl : j+p=j+p)
  let g₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b A b₀ j (rfl : q+r=q+r)
  let g₁ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ (j+p) (rfl : q+r=q+r)
  let σ := j+nativeGraphKellerCellOutDegree21 A 0
  let τ := (j+p)+nativeGraphKellerCellOutDegree21 I 0
  have hσ : σ+1=τ := by
    change (j+(((p-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0))+1 =
      (j+p)+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)
    omega
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fLR.target
  let y := fLR.linear (fL.linear x)
  have hy : fRL.linear (fR.linear x)= -y :=
    (totalExteriorOuterCross_signed21 j σ f₀ f₁ g₀ g₁
      (totalExteriorOuterCross_raw21 F a b (b₀:=b₀) (a₂:=a₂) I j p q r) x).trans
      (congrArg (fun d : ℤ => -((-(twist d g₁)) ((twist j f₀) x))) hσ)
  change put y+put (fRL.linear (fR.linear x))=0
  calc
    _ = put y+put (-y) := congrArg (fun z => put y+put z) hy
    _ = put y+ -(put y) := congrArg (fun z => put y+z) (map_neg put y)
    _ = _ := add_neg_cancel _

#print axioms nativeKellerMixedBarExteriorTotalOuterProducts_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
