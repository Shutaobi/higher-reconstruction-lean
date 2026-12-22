import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! The original exterior-right unary crosses the true left extra.
Its newly preceding suspended degree is one lower, with the same
right Hom differential and the same final graded placement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftRightD_mapId21 {A : Type*} {W : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W] :
    TensorProduct.map (LinearMap.id : A →ₗ[k] A) (LinearMap.id : W →ₗ[k] W) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  exact TensorProduct.map_tmul LinearMap.id LinearMap.id x y

private theorem totalLeftRightD_tail21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    let eA : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
    let eW : NativeKellerMixedBarMiddleRight21 F I →ₗ[k] NativeKellerMixedBarMiddleRight21 F I := LinearMap.id
    nativeKellerMixedBarExteriorTailMap21 F a b I I p eA eW ((M.hom b b₀).d r) =
      nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I p r := by
  intro eA eW
  let eO : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p := LinearMap.id
  let δ := (M.hom b b₀).d r
  have h : TensorProduct.map eA eW = LinearMap.id := totalLeftRightD_mapId21
  exact congrArg (fun f => TensorProduct.map eO (TensorProduct.map f δ)) h

theorem nativeKellerMixedBarExteriorTotalLeftInheritedRightD_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let f₀ := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let f₁ := nativeKellerMixedBarExteriorTotalRightD21 F a b (n-1) iH
    let iB := nativeKellerMixedBarExteriorLeftExtraIndex21 a f₀.target
    nativeKellerMixedBarExteriorTotalRead21 F a b n f₁.target.inner f₁.target.leftDegree f₁.target.rightDegree
      (f₁.linear (s x))+
    nativeKellerMixedBarExteriorTotalRead21 F a b n iB.inner iB.leftDegree iB.rightDegree
      (nativeKellerMixedBarExteriorLeftExtra21 F a b f₀.target.inner f₀.target.leftDegree f₀.target.rightDegree
        (f₀.linear x))=0 := by
  intro iH s f₀ f₁ iB
  let I := i.inner
  let I' := iH.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let d := nativeGraphKellerCellOutDegree21 I 0
  let U := (L.hom i.leftEnd a).X j
  let eO : U →ₗ[k] U := LinearMap.id
  let eA : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
  let eA' : nativeHochTensor31 L I'.aPrefix →ₗ[k] nativeHochTensor31 L I'.aPrefix := LinearMap.id
  let eW : NativeKellerMixedBarMiddleRight21 F I →ₗ[k] NativeKellerMixedBarMiddleRight21 F I := LinearMap.id
  let δ := (M.hom b i.rightEnd).d r
  let t₀ := nativeKellerMixedBarExteriorTailMap21 F a b I I j eA eW δ
  let t₁ := nativeKellerMixedBarExteriorTailMap21 F a b I' I' 0 (TensorProduct.map eO eA) eW δ
  let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b I j (r+1)
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n I' 0 (r+1)
  have hId : TensorProduct.map eO eA=eA' := totalLeftRightD_mapId21
  have hTail : t₁=nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I' 0 r :=
    (congrArg (fun f => nativeKellerMixedBarExteriorTailMap21 F a b I' I' 0 f eW δ) hId).trans
      (totalLeftRightD_tail21 F a b I' 0 r)
  have hPhase : 0+nativeGraphKellerCellOutDegree21 I' 0=(j-1)+d := by
    change 0+(((j-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0) =
      (j-1)+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)
    omega
  have hOld : f₀.linear x=(twist (j+d) t₀) x :=
    congrArg (fun f => (twist (j+d) f) x) (totalLeftRightD_tail21 F a b I j r).symm
  have hNew : f₁.linear (s x)=(twist ((j-1)+d) t₁) (s x) := by
    change (twist (0+nativeGraphKellerCellOutDegree21 I' 0)
        (nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I' 0 r)) (s x) = _
    exact (congrArg (fun q : ℤ =>
      (twist q (nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I' 0 r)) (s x)) hPhase).trans
      (congrArg (fun f => (twist ((j-1)+d) f) (s x)) hTail.symm)
  have hSigned : (twist ((j-1)+d) t₁) (s x)= -(s' ((twist (j+d) t₀) x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorTailMap_signedExtra21 F a b I I j d eA eW δ) x
  have hPair : f₁.linear (s x)= -(s' (f₀.linear x)) :=
    hNew.trans (hSigned.trans (congrArg (fun z => -(s' z)) hOld.symm))
  let y := s' (f₀.linear x)
  change read (f₁.linear (s x))+read y=0
  calc
    _ = read (-y)+read y := congrArg (fun z => read z+read y) hPair
    _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalLeftInheritedRightD_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
