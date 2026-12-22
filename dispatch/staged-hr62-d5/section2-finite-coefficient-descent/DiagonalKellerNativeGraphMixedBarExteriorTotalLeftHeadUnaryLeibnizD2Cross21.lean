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

private theorem leftBoundaryUnary_mapTwist21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (j : ℤ) (f : X →ₗ[k] Y) (x : X) :
    f (twist j x)=twist j (f x) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,map_neg]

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
  let X' : NativeGraphKellerCellInput21 F J := (g ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] B)
  let XU : NativeGraphKellerCellInput21 F U.target := ((-(L.hom a₁ a₂).d p g) ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] B)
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
  let gO := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let gD := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : (j+1)+p=(j+1)+p)
  let gU := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+(p+1)=j+(p+1))
  let u := nativeKellerMixedBarExteriorCarryInside21 F a b J U j r
  let dO := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I (j+p) r
  let Q := (n+1)+1
  let read := fun ℓ : ℤ => nativeKellerMixedBarExteriorTotalRead21 F a b Q I ℓ r
  let atLeft := fun ℓ : ℤ => nativeKellerMixedBarExteriorTotalLeftAt21 F a b Q I ℓ r X y
  have hO : gO x=μ ⊗ₜ[k] (X ⊗ₜ[k] y) :=
    nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r
      (rfl : j+p=j+p) o g A (z ⊗ₜ[k] B) y
  have hDO₀ : gD (fD.linear x)=μD ⊗ₜ[k] (X ⊗ₜ[k] y) :=
    (congrArg gD (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b J j r o (X' ⊗ₜ[k] y))).trans
      (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r
        (rfl : (j+1)+p=(j+1)+p) o' g A (z ⊗ₜ[k] B) y)
  have hOD₀ : dO (gO x)=dμ ⊗ₜ[k] (X ⊗ₜ[k] y) :=
    (congrArg dO hO).trans
      (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b I (j+p) r μ (X ⊗ₜ[k] y))
  have hU : u x=o ⊗ₜ[k] (XU ⊗ₜ[k] y) := leftBoundaryUnary_headRaw21 F a b I j p r o g v z B y
  have hUO₀ : gU (u x)=(-μU) ⊗ₜ[k] (X ⊗ₜ[k] y) :=
    (congrArg gU hU).trans
      ((nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r
        (rfl : j+(p+1)=j+(p+1)) o (-g') A (z ⊗ₜ[k] B) y).trans
        (congrArg (fun q => q ⊗ₜ[k] (X ⊗ₜ[k] y))
          (map_neg (L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+(p+1)=j+(p+1)) o) g')))
  have hOD : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOD (fO.linear x)=atLeft ((j+p)+1) (twist j dμ) := by
    let ρ := read ((j+p)+1)
    calc
      _ = ρ (dO ((twist j gO) x)) :=
        LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b Q I ((j+p)+1) r fOD.target.total).symm
          (fOD.linear (fO.linear x))
      _ = twist j (ρ (dO (gO x))) := leftBoundaryUnary_twistRead21 j gO (ρ.comp dO) x
      _ = twist j (atLeft ((j+p)+1) dμ) := congrArg (fun q => twist j (ρ q)) hOD₀
      _ = _ := (leftBoundaryUnary_mapTwist21 j (atLeft ((j+p)+1)) dμ).symm
  have hDO : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDO (fD.linear x)=atLeft ((j+p)+1) (twist (j+1) μD') := by
    let ρ := read ((j+1)+p)
    calc
      _ = ρ ((twist (j+1) gD) (fD.linear x)) :=
        LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b Q I ((j+1)+p) r fDO.target.total).symm
          (fDO.linear (fD.linear x))
      _ = twist (j+1) (ρ (gD (fD.linear x))) := leftBoundaryUnary_twistRead21 (j+1) gD ρ (fD.linear x)
      _ = twist (j+1) (atLeft ((j+1)+p) μD) := congrArg (fun q => twist (j+1) (ρ q)) hDO₀
      _ = atLeft ((j+1)+p) (twist (j+1) μD) := (leftBoundaryUnary_mapTwist21 (j+1) (atLeft ((j+1)+p)) μD).symm
      _ = _ := (nativeKellerMixedBarExteriorTotalLeftAt_cast21 F a b Q I r eD X y (twist (j+1) μD)).trans
        (congrArg (atLeft ((j+p)+1)) (nativeKellerMixedBarExteriorLeftTwistProduct_cast21 (L:=L) a eD (j+1) o' g))
  have hUO : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUO (fU.linear x)=atLeft ((j+p)+1) (-μU') := by
    let ρ := read (j+(p+1))
    calc
      _ = ρ ((twist j gU) ((twist j u) x)) :=
        LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b Q I (j+(p+1)) r fUO.target.total).symm
          (fUO.linear (fU.linear x))
      _ = ρ (gU (u x)) := congrArg ρ (leftBoundaryUnary_twistTwice21 j u gU x)
      _ = atLeft (j+(p+1)) (-μU) := congrArg ρ hUO₀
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
