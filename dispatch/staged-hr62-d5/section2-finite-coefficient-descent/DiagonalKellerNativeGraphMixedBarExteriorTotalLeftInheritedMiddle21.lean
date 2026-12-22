import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! The actual P_F unary term anticommutes with the original left
extra on every exterior cell. The unused tail maps are the actual
slot identities. The unsuspended middle sign is j+deg A before,
and (j-1)+deg A after, in the one common original output grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalMiddlePhase_tensor21 {O : Type*} {A : Type*} {P : Type*} {P' : Type*}
    {B : Type*} {R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A]
    [AddCommGroup P] [Module k P] [AddCommGroup P'] [Module k P']
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
    (j d : ℤ) (o : O →ₗ[k] O) (a₀ : A →ₗ[k] A) (f : P →ₗ[k] P') (b₀ : B →ₗ[k] B) (r : R →ₗ[k] R) :
    twist j (TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map (twist d f) b₀)) r)) =
      twist (j+d) (TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map f b₀)) r)) := by
  let q := TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map f b₀)) r)
  have h : TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map (twist d f) b₀)) r) =
      twist d q := by
    rw [nativeKellerBarTensorMap_twistLeft21 d f b₀,
      nativeKellerBarTensorMap_twistRight21 d a₀ (TensorProduct.map f b₀),
      nativeKellerBarTensorMap_twistLeft21 d (TensorProduct.map a₀ (TensorProduct.map f b₀)) r,
      nativeKellerBarTensorMap_twistRight21 d o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map f b₀)) r)]
  exact (congrArg (twist j) h).trans (DiagonalRight.twist_sum j d q).symm

private theorem totalMiddlePhase_normal21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    let f := nativeKellerMixedInternalFaceMiddleD21 F I
    let eA : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
    let eB : nativeHochTensor31 M I.bSuffix →ₗ[k] nativeHochTensor31 M I.bSuffix := LinearMap.id
    let eR : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
    let G := TensorProduct.map ((M.hom I.cutB (F.obj I.cutA)).d I.middleDegree) eB
    twist p (nativeKellerMixedBarExteriorCarryInside21 F a b I f p r) =
      twist (p+nativeHochDeg31 I.aPrefix)
        (nativeKellerMixedBarExteriorTailMap21 F a b I f.target p eA G eR) := by
  intro f eA eB eR G
  let eO : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p := LinearMap.id
  exact totalMiddlePhase_tensor21 p (nativeHochDeg31 I.aPrefix) eO eA
    ((M.hom I.cutB (F.obj I.cutA)).d I.middleDegree) eB eR

theorem nativeKellerMixedBarExteriorTotalLeftInheritedMiddle_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let f₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedInternalFaceMiddleD21 F i.inner)
    let f₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
      (nativeKellerMixedInternalFaceMiddleD21 F iH.inner)
    let iB := nativeKellerMixedBarExteriorLeftExtraIndex21 a f₀.target
    nativeKellerMixedBarExteriorTotalRead21 F a b n f₁.target.inner f₁.target.leftDegree f₁.target.rightDegree
      (f₁.linear (s x))+
    nativeKellerMixedBarExteriorTotalRead21 F a b n iB.inner iB.leftDegree iB.rightDegree
      (nativeKellerMixedBarExteriorLeftExtra21 F a b f₀.target.inner f₀.target.leftDegree f₀.target.rightDegree
        (f₀.linear x))=0 := by
  intro iH s f₀ f₁ iB
  let I := i.inner
  let J := f₀.target.inner
  let I' := iH.inner
  let J' := iB.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let d := nativeHochDeg31 I.aPrefix
  let U := (L.hom i.leftEnd a).X j
  let eO : U →ₗ[k] U := LinearMap.id
  let eA : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
  let eA' : nativeHochTensor31 L I'.aPrefix →ₗ[k] nativeHochTensor31 L J'.aPrefix := LinearMap.id
  let eB : nativeHochTensor31 M I.bSuffix →ₗ[k] nativeHochTensor31 M I.bSuffix := LinearMap.id
  let eR : (M.hom b i.rightEnd).X r →ₗ[k] (M.hom b i.rightEnd).X r := LinearMap.id
  let G := TensorProduct.map ((M.hom I.cutB (F.obj I.cutA)).d I.middleDegree) eB
  let t₀ := nativeKellerMixedBarExteriorTailMap21 F a b I J j eA G eR
  let t₁ := nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 eA' G eR
  let t₂ := nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 (TensorProduct.map eO eA) G eR
  let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' 0 r
  have hId : TensorProduct.map eO eA=eA' := by
    apply TensorProduct.ext'
    intro o z
    exact TensorProduct.map_tmul eO eA o z
  have hTail : t₁=t₂ :=
    congrArg (fun f => nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 f G eR) hId.symm
  have hPhase : 0+nativeHochDeg31 I'.aPrefix=(j-1)+d := by
    change 0+(j-1+nativeHochDeg31 I.aPrefix)=(j-1)+d
    omega
  have hOld : f₀.linear x=(twist (j+d) t₀) x :=
    LinearMap.congr_fun (totalMiddlePhase_normal21 F a b I j r) x
  have hNew : f₁.linear (s x)=(twist ((j-1)+d) t₂) (s x) := by
    have he : f₁.linear (s x)=(twist (0+nativeHochDeg31 I'.aPrefix) t₁) (s x) :=
      LinearMap.congr_fun (totalMiddlePhase_normal21 F a b I' 0 r) (s x)
    exact he.trans ((congrArg (fun q : ℤ => (twist q t₁) (s x)) hPhase).trans
      (congrArg (fun f => (twist ((j-1)+d) f) (s x)) hTail))
  have hNeg : (twist ((j-1)+d) t₂) (s x)= -(s' ((twist (j+d) t₀) x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorTailMap_signedExtra21 F a b I J j d eA G eR) x
  have hPair : f₁.linear (s x)= -(s' (f₀.linear x)) :=
    hNew.trans (hNeg.trans (congrArg (fun z => -(s' z)) hOld.symm))
  let y := s' (f₀.linear x)
  change read (f₁.linear (s x))+read y=0
  calc
    _ = read (-y)+read y := congrArg (fun z => read z+read y) hPair
    _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalLeftInheritedMiddle_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
