import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftOneHorizontalAug21V2

/-! On the original one-B cell the actual seam comes before the
right exterior. Its projected common phase is j+m, with the exterior
negative, so it is the transported seam-minus-exterior boundary.
This is the opposite horizontal sign order from the one-A case. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightOne_twistApply21 {X Y : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (j : ℤ) (g : X →ₗ[k] Y) (z : X) :
    (twist j g) z=twist j (g z) := by
  by_cases hj : j%2=0
  · simp only [twist,if_pos hj]
  · simp only [twist,if_neg hj,LinearMap.neg_apply]

private theorem totalRightOne_twistSub21 {X : Type*} [AddCommGroup X] (j : ℤ) (z₁ z₂ : X) :
    twist j z₁ + -twist j z₂ = twist j (z₁-z₂) := by
  by_cases hj : j%2=0
  · simp only [twist,if_pos hj,sub_eq_add_neg]
  · simp only [twist,if_neg hj,sub_eq_add_neg,neg_add_rev]
    exact add_comm _ _

theorem nativeKellerMixedBarExteriorTotalRightOneHorizontalAug21 {n : ℤ}
    (c : S) (d b₀ : T) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeKellerMixedAppendLastB21 (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c) b₀ p) j r=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m)
    (g : (M.hom b₀ d).X p) (y : (M.hom b b₀).X r) :
    let I : NativeGraphKellerIndex21 d c := ⟨c,d,.nil c,m,.nil d⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,c,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩
    let fO := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e
    let fS := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedRightSeamFace21 F (b₂:=d) (.nil c) (.nil b₀) m p)
    let α := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
    let β := nativeHochPureTensor31 (L:=M) (.nil b₀) PUnit.unit
    let t₀ : NativeKellerMixedBarGradedExteriorCell21 F a b n i :=
      o ⊗ₜ[k] ((α ⊗ₜ[k] (x ⊗ₜ[k] (g ⊗ₜ[k] β))) ⊗ₜ[k] y)
    nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀ +
       nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀)=0 := by
  intro I i fO fS α β t₀
  let P := nativeKellerMixedBarExteriorTotalZeroProject21 F a b (n+1)
  have hD : j+(m+r)+p=n+1 := by
    have e' := e
    change j+((0+(m+(p-1+0)))+0+r)=n at e'
    omega
  let E := nativeKellerMixedBarZeroDegreeTransport21 F a b hD
  let i₀ : NativeKellerMixedBarZeroIndex21 S T (j+(m+r)) := ⟨c,b₀,j,m,r,m+r,rfl,rfl⟩
  let oOld := nativeKellerMixedBarRightOneOuterFace21 F a b i₀ d p o x g y
  let sOld := nativeKellerMixedBarRightOneSeamFace21 F a b i₀ d p o x g y
  let z := M.m (a:=b₀) (b:=d) (c:=F.obj c) (rfl : m+p=m+p) x g
  let w := M.m (a:=b) (b:=b₀) (c:=d) (rfl : p+r=p+r) g y
  let QO := P.comp (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fO.target)
  let QS := P.comp (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fS.target)
  let β' := nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit
  let mid := nativeKellerMixedBarExteriorMiddleAt21 F a b fS.target.inner j r o α β y
  have eO : j+(m+(p+r))=n+1 := by omega
  have eS : j+((m+p)+r)=n+1 := by omega
  have tO : QO (o ⊗ₜ[k] ((α ⊗ₜ[k] (x ⊗ₜ[k] β')) ⊗ₜ[k] w))=E oOld :=
    (nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c d j m (p+r) fO.target.total eO o x w).trans
      (nativeKellerMixedBarZeroDegreeTransport_pure21 F a b hD c d j m (p+r) (i₀.rightOneOuter d p).innerDegree
        (i₀.rightOneOuter d p).inner_eq (i₀.rightOneOuter d p).outer_eq eO o x w).symm
  have tS : QS (mid z)=E sOld :=
    (nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c b₀ j (m+p) r fS.target.total eS o z y).trans
      (nativeKellerMixedBarZeroDegreeTransport_pure21 F a b hD c b₀ j (m+p) r (i₀.rightOneSeam p).innerDegree
        (i₀.rightOneSeam p).inner_eq (i₀.rightOneSeam p).outer_eq eS o z y).symm
  let q : NativeGraphKellerCellInput21 F I := α ⊗ₜ[k] (x ⊗ₜ[k] β')
  let U : NativeGraphKellerCellInput21 F i.inner := α ⊗ₜ[k] (x ⊗ₜ[k] (g ⊗ₜ[k] β))
  let split := nativeKellerMixedLastBSplit21 F I b₀ p
  have hSplit : split U=q ⊗ₜ[k] g :=
    nativeKellerMixedLastBSplit_pure21 F I (b₀:=b₀) (p:=p) α x PUnit.unit g
  have hBack : split.symm (q ⊗ₜ[k] g)=U :=
    (congrArg split.symm hSplit.symm).trans (split.symm_apply_apply U)
  let rawO := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
  have inEq : o ⊗ₜ[k] (split.symm (q ⊗ₜ[k] g) ⊗ₜ[k] y)=t₀ :=
    congrArg (fun z => o ⊗ₜ[k] (z ⊗ₜ[k] y)) hBack
  have rawO_read : rawO t₀=o ⊗ₜ[k] (q ⊗ₜ[k] w) :=
    (congrArg rawO inEq.symm).trans
      (nativeKellerMixedBarExteriorRightRawOuter_split21 F a b I b₀ j (rfl : p+r=p+r) o q g y)
  have hPhase : j+nativeGraphKellerCellOutDegree21 I 0=j+m := by
    change j+((0+(m+0))+0)=j+m
    omega
  have ho : P (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀)= -twist (j+m) (E oOld) := by
    change QO ((-(twist (j+nativeGraphKellerCellOutDegree21 I 0) rawO)) t₀)=_
    rw [LinearMap.neg_apply,map_neg,hPhase,totalRightOne_twistApply21,twist_map,rawO_read,tO]
  let J := nativeKellerMixedRightSeamFace21 F (b₂:=d) (.nil c) (.nil b₀) m p
  let carry := nativeKellerMixedBarExteriorCarryInside21 F a b i.inner J j r
  have hInner : J.linear U=α ⊗ₜ[k] (twist m z ⊗ₜ[k] β) := by
    have h₀ : twist (nativeHochDeg31 (.nil c)) (twist m z)=twist m z := by
      change twist (0 : ℤ) (twist m z)=_
      simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
    exact (nativeKellerMixedRightTensorAction_tmul21 F (.nil c) (.nil b₀) α x g β).trans
      (congrArg (fun a => α ⊗ₜ[k] (a ⊗ₜ[k] β)) h₀)
  have rawS_read : carry t₀=mid (twist m z) := by
    let O := (L.hom c a).X j
    let R := (M.hom b b₀).X r
    change TensorProduct.map (LinearMap.id : O →ₗ[k] O)
      (TensorProduct.map J.linear (LinearMap.id : R →ₗ[k] R)) (o ⊗ₜ[k] (U ⊗ₜ[k] y))=_
    simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun a => o ⊗ₜ[k] (a ⊗ₜ[k] y)) hInner
  have hs : P (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀)=twist (j+m) (E sOld) := by
    let v := QS.comp mid
    change QS ((twist j carry) t₀)=_
    rw [totalRightOne_twistApply21,twist_map,rawS_read]
    change twist j (v (twist m z))=_
    have h₀ : v z=E sOld := tS
    rw [twist_map,h₀,DiagonalRight.twist_sum]
  have hProj : P (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀+
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀)=E (twist (j+m) (sOld-oOld)) := by
    rw [map_add,hs,ho,totalRightOne_twistSub21,←map_sub,←twist_map]
  have hOld : nativeKellerMixedBarZeroAug21 F a b (j+(m+r)+p) (sOld-oOld)=0 := by
    have H := nativeKellerMixedBarZeroAug_rightOneBoundary21 F a b i₀ d p o x g y
    change nativeKellerMixedBarZeroAug21 F a b (j+(m+r)+p) (oOld-sOld)=0 at H
    rw [map_sub,sub_eq_zero] at H
    rw [map_sub,sub_eq_zero]
    exact H.symm
  change nativeKellerMixedBarZeroAug21 F a b (n+1) (P
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀+
     nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀))=0
  exact (congrArg (nativeKellerMixedBarZeroAug21 F a b (n+1)) hProj).trans
    (nativeKellerMixedBarZeroAug_transportTwist_zero21 F a b hD (j+m) (sOld-oOld) hOld)

#print axioms nativeKellerMixedBarExteriorTotalRightOneHorizontalAug21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
