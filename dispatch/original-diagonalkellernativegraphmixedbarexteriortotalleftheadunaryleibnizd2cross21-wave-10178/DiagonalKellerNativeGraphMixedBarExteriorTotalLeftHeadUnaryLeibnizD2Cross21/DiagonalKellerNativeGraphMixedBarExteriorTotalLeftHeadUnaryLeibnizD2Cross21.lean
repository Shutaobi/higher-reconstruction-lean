import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftHeadLeibnizValues21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The three live paths at the left exterior product of TotalD²:
product then outside unary, outside unary then product, and the
actual first suspended A unary then product. The exterior L.m
Leibniz rule cancels these after transport to the common grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem leftBoundaryUnary_twistRead21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    g ((twist j f) x)=twist j (g (f x)) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg]

private theorem leftBoundaryUnary_twistTwice21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    (twist j g) ((twist j f) x)=g (f x) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg,neg_neg]

private theorem leftBoundaryUnary_headRaw21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p)
    (v : nativeHochTuple31 L I.aPrefix) (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (w : nativeHochTensor31 M I.bSuffix) (y : (M.hom b b₀).X r) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let U := nativeKellerMixedInternalFaceFromA21 F J (nativeKellerBarSideUnaryHead21 L (z:=a₂) I.aPrefix 0 p)
    let raw := nativeKellerMixedBarExteriorCarryInside21 F a b J U j r
    let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
    raw (o ⊗ₜ[k] (((g ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] w)) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((((-(L.hom a₁ a₂).d p g) ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] w)) ⊗ₜ[k] y) := by
  intro J U raw A
  let u := nativeKellerBarSideUnaryHead21 L (z:=a₂) I.aPrefix 0 p
  have hu : u.linear (g ⊗ₜ[k] A)=(-(L.hom a₁ a₂).d p g) ⊗ₜ[k] A := by
    simpa only [twist,if_pos (show (0 : ℤ)%2=0 by decide)] using
      (nativeKellerBarSideUnaryHead_pure21 L I.aPrefix 0 g v)
  change (TensorProduct.map (LinearMap.id : (L.hom a₂ a).X j →ₗ[k] (L.hom a₂ a).X j)
      (TensorProduct.map (TensorProduct.map u.linear LinearMap.id)
        (LinearMap.id : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r)))
        (o ⊗ₜ[k] (((g ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] w)) ⊗ₜ[k] y)) = _
  simp only [TensorProduct.map_tmul,LinearMap.id_apply,hu]

private theorem leftBoundaryUnary_outraw21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p)
    (A : nativeHochTensor31 L I.aPrefix) (Z : NativeKellerMixedBarMiddleRight21 F I) (y : (M.hom b b₀).X r) :
    let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
    let d := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I (j+p) r
    let t := (A ⊗ₜ[k] Z) ⊗ₜ[k] y
    let x := o ⊗ₜ[k] (((g ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y)
    let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o g
    d ((twist j f) x)=twist j ((L.hom a₁ a).d (j+p) μ) ⊗ₜ[k] t := by
  intro f d t x μ
  let dμ := (L.hom a₁ a).d (j+p) μ
  let pack := (TensorProduct.mk k ((L.hom a₁ a).X ((j+p)+1))
    (NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r)).flip t
  have h : d (f x)=pack dμ :=
    (congrArg d (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b
      (a₂:=a₂) I r (rfl : j+p=j+p) o g A Z y)).trans
      (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b I (j+p) r μ t)
  exact (leftBoundaryUnary_twistRead21 j f d x).trans
    ((congrArg (twist j) h).trans (twist_map pack j dμ).symm)

private theorem leftBoundaryUnary_rawout21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p)
    (A : nativeHochTensor31 L I.aPrefix) (Z : NativeKellerMixedBarMiddleRight21 F I) (y : (M.hom b b₀).X r) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let d := nativeKellerMixedBarExteriorLeftOutsideD21 F a b J j r
    let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : (j+1)+p=(j+1)+p)
    let t := (A ⊗ₜ[k] Z) ⊗ₜ[k] y
    let x := o ⊗ₜ[k] (((g ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y)
    let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : (j+1)+p=(j+1)+p) ((L.hom a₂ a).d j o) g
    (twist (j+1) f) (d x)=twist (j+1) μ ⊗ₜ[k] t := by
  intro J d f t x μ
  let o' := (L.hom a₂ a).d j o
  let pack := (TensorProduct.mk k ((L.hom a₁ a).X ((j+1)+p))
    (NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r)).flip t
  have h : f (d x)=pack μ :=
    (congrArg f (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b J j r o
      (((g ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y))).trans
      (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂)
        I r (rfl : (j+1)+p=(j+1)+p) o' g A Z y)
  have hs : (twist (j+1) f) (d x)=twist (j+1) (f (d x)) :=
    leftBoundaryUnary_twistRead21 (j+1) f LinearMap.id (d x)
  exact hs.trans ((congrArg (twist (j+1)) h).trans (twist_map pack (j+1) μ).symm)

private theorem leftBoundaryUnary_headtoraw21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p)
    (v : nativeHochTuple31 L I.aPrefix) (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (B : nativeHochTensor31 M I.bSuffix) (y : (M.hom b b₀).X r) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let U := nativeKellerMixedInternalFaceFromA21 F J (nativeKellerBarSideUnaryHead21 L (z:=a₂) I.aPrefix 0 p)
    let u := nativeKellerMixedBarExteriorCarryInside21 F a b J U j r
    let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+(p+1)=j+(p+1))
    let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
    let t := (A ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] y
    let x := o ⊗ₜ[k] (((g ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] y)
    let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+(p+1)=j+(p+1)) o ((L.hom a₁ a₂).d p g)
    (twist j f) ((twist j u) x)=(-μ) ⊗ₜ[k] t := by
  intro J U u f A t x μ
  let g' := (L.hom a₁ a₂).d p g
  have hU : u x=o ⊗ₜ[k] (((-g' ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] y) :=
    leftBoundaryUnary_headRaw21 F a b I j p r o g v z B y
  have ho : f (u x)=(-μ) ⊗ₜ[k] t :=
    (congrArg f hU).trans
      ((nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r
        (rfl : j+(p+1)=j+(p+1)) o (-g') A (z ⊗ₜ[k] B) y).trans
        (congrArg (fun h => h ⊗ₜ[k] t)
          (map_neg (L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+(p+1)=j+(p+1)) o) g')))
  exact (leftBoundaryUnary_twistTwice21 j u f x).trans ho

private theorem leftBoundaryUnary_faceRead_apply21 {n : ℤ} {i : NativeKellerMixedBarExteriorIndex21 S T n}
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b f x =
      nativeKellerMixedBarExteriorTotalRead21 F a b (n+1) f.target.inner f.target.leftDegree
        f.target.rightDegree (f.linear x) := by
  rcases f with ⟨⟨b₀,a₁,I,j,r,e⟩,d⟩
  exact LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b (n+1) I j r e).symm (d x)

theorem nativeKellerMixedBarExteriorTotalLeftHeadUnaryLeibniz_cross21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,J,j,r,e⟩
    let U := nativeKellerMixedInternalFaceFromA21 F J (nativeKellerBarSideUnaryHead21 L (z:=a₂) I.aPrefix 0 p)
    let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fD := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
    let fOD := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fO.target
    let fDO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I (j+1) p r fD.target.total
    let fUO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j (p+1) r fU.target.total
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOD).comp fO.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDO).comp fD.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUO).comp fU.linear=0 := by
  intro J i U fU fD fO fOD fDO fUO
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  rcases aT with ⟨g,v⟩
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix bT
  let X : NativeGraphKellerCellInput21 F I := A ⊗ₜ[k] (z ⊗ₜ[k] B)
  let o' := (L.hom a₂ a).d j o
  let g' := (L.hom a₁ a₂).d p g
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o g
  let dμ := (L.hom a₁ a).d (j+p) μ
  let μD := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : (j+1)+p=(j+1)+p) o' g
  let μU := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+(p+1)=j+(p+1)) o g'
  let eD : (j+1)+p=(j+p)+1 := by omega
  let eU : j+(p+1)=(j+p)+1 := (add_assoc j p 1).symm
  let μD' := L.m (a:=a₁) (b:=a₂) (c:=a) eD o' g
  let μU' := L.m (a:=a₁) (b:=a₂) (c:=a) eU o g'
  let Q := (n+1)+1
  let read := fun ℓ : ℤ => nativeKellerMixedBarExteriorTotalRead21 F a b Q I ℓ r
  let atLeft := fun ℓ : ℤ => nativeKellerMixedBarExteriorTotalLeftAt21 F a b Q I ℓ r X y
  have hOD : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOD (fO.linear x)=atLeft ((j+p)+1) (twist j dμ) :=
    (leftBoundaryUnary_faceRead_apply21 F a b fOD (fO.linear x)).trans
        (congrArg (read ((j+p)+1)) (leftBoundaryUnary_outraw21 F a b I j p r o g A (z ⊗ₜ[k] B) y))
  have hDO : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDO (fD.linear x)=atLeft ((j+p)+1) (twist (j+1) μD') := by
    calc
      _ = read ((j+1)+p) (fDO.linear (fD.linear x)) :=
        leftBoundaryUnary_faceRead_apply21 F a b fDO (fD.linear x)
      _ = atLeft ((j+1)+p) (twist (j+1) μD) :=
        congrArg (read ((j+1)+p)) (leftBoundaryUnary_rawout21 F a b I j p r o g A (z ⊗ₜ[k] B) y)
      _ = _ := (nativeKellerMixedBarExteriorTotalLeftAt_cast21 F a b Q I r eD X y (twist (j+1) μD)).trans
        (congrArg (atLeft ((j+p)+1)) (nativeKellerMixedBarExteriorLeftTwistProduct_cast21 (L:=L) a eD (j+1) o' g))
  have hUO : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUO (fU.linear x)=atLeft ((j+p)+1) (-μU') := by
    calc
      _ = read (j+(p+1)) (fUO.linear (fU.linear x)) :=
        leftBoundaryUnary_faceRead_apply21 F a b fUO (fU.linear x)
      _ = atLeft (j+(p+1)) (-μU) :=
        congrArg (read (j+(p+1))) (leftBoundaryUnary_headtoraw21 F a b I j p r o g v z B y)
      _ = _ := (nativeKellerMixedBarExteriorTotalLeftAt_cast21 F a b Q I r eU X y (-μU)).trans
        (congrArg (atLeft ((j+p)+1)) (nativeKellerMixedBarExteriorLeftNegProduct_cast21 (L:=L) a eU o g'))
  let f := atLeft ((j+p)+1)
  have hp : twist j dμ+twist (j+1) μD'+ -μU'=0 :=
    nativeKellerMixedBarExteriorLeftHeadLeibniz_values21 F a j p o g eD eU
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOD (fO.linear x)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDO (fD.linear x)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUO (fU.linear x)=0
  calc
    _ = (f (twist j dμ)+f (twist (j+1) μD'))+f (-μU') :=
      congrArg₂ (fun x y => x+y) (congrArg₂ (fun x y => x+y) hOD hDO) hUO
    _ = f (twist j dμ+twist (j+1) μD'+ -μU') :=
      (congrArg (fun u => u+f (-μU')) (map_add f _ _).symm).trans (map_add f _ _).symm
    _ = _ := (congrArg f hp).trans (map_zero f)

#print axioms nativeKellerMixedBarExteriorTotalLeftHeadUnaryLeibniz_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
