import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugment21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarOneStage21

/-! On the literal one-A cell, project the actual two horizontal
terms to the old outer-minus-seam boundary, with the common exterior
phase and the genuine total-degree transport. Thus their augmented
sum vanishes. No unary face enters this comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarZeroDegreeTransport_pure21 {N n : ℤ} (e : N=n)
    (c : S) (d : T) (j m r s : ℤ) (h₀ : m+r=s) (h₁ : j+s=N) (h : j+(m+r)=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    nativeKellerMixedBarZeroDegreeTransport21 F a b e
        (nativeKellerMixedBarZeroPure21 F a b N ⟨c,d,j,m,r,s,h₀,h₁⟩ o x y) =
      nativeKellerMixedBarZeroPure21 F a b n (nativeKellerMixedBarExteriorTotalZeroIndex21 c d j m r h) o x y := by
  cases e
  subst s
  rfl

theorem nativeKellerMixedBarZeroAug_transportTwist_zero21 {N n : ℤ} (e : N=n) (j : ℤ)
    (z : NativeKellerMixedBarZero21 F a b N) (hz : nativeKellerMixedBarZeroAug21 F a b N z=0) :
    nativeKellerMixedBarZeroAug21 F a b n (nativeKellerMixedBarZeroDegreeTransport21 F a b e (twist j z))=0 := by
  cases e
  change nativeKellerMixedBarZeroAug21 F a b N (twist j z)=0
  rw [twist_map,hz]
  by_cases hj : j%2=0
  · simp only [twist,if_pos hj]
  · simp only [twist,if_neg hj,neg_zero]

private theorem totalLeftOne_twistApply21 {X Y : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (j : ℤ) (g : X →ₗ[k] Y) (z : X) :
    (twist j g) z=twist j (g z) := by
  by_cases hj : j%2=0
  · simp only [twist,if_pos hj]
  · simp only [twist,if_neg hj,LinearMap.neg_apply]

private theorem totalLeftOne_twistSub21 {X : Type*} [AddCommGroup X] (j : ℤ) (z₁ z₂ : X) :
    twist j z₁+twist j (-z₂)=twist j (z₁-z₂) := by
  by_cases hj : j%2=0
  · simp only [twist,if_pos hj,sub_eq_add_neg]
  · simp only [twist,if_neg hj,sub_eq_add_neg,neg_add_rev]
    exact add_comm _ _

theorem nativeKellerMixedBarExteriorTotalLeftOneHorizontalAug21 {n : ℤ}
    (c a₁ : S) (d : T) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₁ p (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c)) j r=n)
    (o : (L.hom a₁ a).X j) (g : (L.hom c a₁).X p)
    (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    let I : NativeGraphKellerIndex21 d c := ⟨c,d,.nil c,m,.nil d⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨d,a₁,nativeGraphKellerIndexPrepend21 a₁ p I,j,r,e⟩
    let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b I j p r e
    let fS := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedLeftSeamFace21 F (a₀:=c) (.nil a₁) (.nil d) p m)
    let α := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
    let β := nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit
    let t₀ : NativeKellerMixedBarGradedExteriorCell21 F a b n i :=
      o ⊗ₜ[k] ((((g ⊗ₜ[k] α) ⊗ₜ[k] (x ⊗ₜ[k] β)) ⊗ₜ[k] y))
    nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀ +
       nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀)=0 := by
  intro I i fO fS α β t₀
  let P := nativeKellerMixedBarExteriorTotalZeroProject21 F a b (n+1)
  let oldOut := j+(m+r)+p
  have hD : oldOut=n+1 := by
    unfold oldOut
    change j+(((p-1+0)+(m+0))+0+r)=n at e
    omega
  let E := nativeKellerMixedBarZeroDegreeTransport21 F a b hD
  let i₀ : NativeKellerMixedBarZeroIndex21 S T (j+(m+r)) := ⟨a₁,d,j,m,r,m+r,rfl,rfl⟩
  let oOld := nativeKellerMixedBarLeftOneOuterFace21 F a b i₀ c p o g x y
  let sOld := nativeKellerMixedBarLeftOneSeamFace21 F a b i₀ c p o g x y
  let z := M.m (a:=d) (b:=F.obj c) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push c a₁ p g) x
  let w := L.m (a:=c) (b:=a₁) (c:=a) (rfl : j+p=j+p) o g
  let QO := P.comp (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fO.target)
  let QS := P.comp (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fS.target)
  let α' := nativeHochPureTensor31 (L:=L) (.nil a₁) PUnit.unit
  let mid := nativeKellerMixedBarExteriorMiddleAt21 F a b fS.target.inner j r o α' β y
  have eO : (j+p)+(m+r)=n+1 := by dsimp only [oldOut] at hD; omega
  have eS : j+((p+m)+r)=n+1 := by dsimp only [oldOut] at hD; omega
  have tO : QO (w ⊗ₜ[k] ((α ⊗ₜ[k] (x ⊗ₜ[k] β)) ⊗ₜ[k] y))=E oOld :=
    (nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c d (j+p) m r fO.target.total eO w x y).trans
      (nativeKellerMixedBarZeroDegreeTransport_pure21 F a b hD c d (j+p) m r (m+r)
        (i₀.leftOneOuter c p).inner_eq (i₀.leftOneOuter c p).outer_eq eO w x y).symm
  have tS : QS (mid z)=E sOld :=
    (nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b a₁ d j (p+m) r fS.target.total eS o z y).trans
      (nativeKellerMixedBarZeroDegreeTransport_pure21 F a b hD a₁ d j (p+m) r (p+(m+r))
        (i₀.leftOneSeam p).inner_eq (i₀.leftOneSeam p).outer_eq eS o z y).symm
  let rawO := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₁) I r (rfl : j+p=j+p)
  have rawO_read : rawO t₀=w ⊗ₜ[k] ((α ⊗ₜ[k] (x ⊗ₜ[k] β)) ⊗ₜ[k] y) :=
    nativeKellerMixedBarExteriorLeftOuter_pure21 F a b I r (rfl : j+p=j+p) o g α (x ⊗ₜ[k] β) y
  have ho : P (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀)=twist j (E oOld) := by
    change QO ((twist j rawO) t₀)=_
    rw [totalLeftOne_twistApply21,twist_map,rawO_read,tO]
  have rawS_read : fS.linear t₀=mid (twist (j+0) (-z)) :=
    nativeKellerMixedBarExteriorLeftSeam_pure21 F a b (.nil a₁) (.nil d) j p m r o PUnit.unit g x β y
  have hs : P (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀)=twist j (-(E sOld)) := by
    let v := QS.comp mid
    calc
      _ = v (twist j (-z)) := by
        change QS (fS.linear t₀)=_
        rw [rawS_read,add_zero]
        rfl
      _ = twist j (-(E sOld)) := by
        rw [twist_map,map_neg]
        exact congrArg (fun z => twist j (-z)) tS
  let wOld := nativeKellerMixedBarLeftOneBoundary21 F a b i₀ c p o g x y
  have hProj : P (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀+
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀)=E (twist j wOld) := by
    change _=E (twist j (oOld-sOld))
    rw [map_add,ho,hs,totalLeftOne_twistSub21,←map_sub,←twist_map]
  change nativeKellerMixedBarZeroAug21 F a b (n+1) (P
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fO t₀+
     nativeKellerMixedBarExteriorTotalFaceRead21 F a b fS t₀))=0
  exact (congrArg (nativeKellerMixedBarZeroAug21 F a b (n+1)) hProj).trans
    (nativeKellerMixedBarZeroAug_transportTwist_zero21 F a b hD j wOld
      (nativeKellerMixedBarZeroAug_leftOneBoundary21 F a b i₀ c p o g x y))

#print axioms nativeKellerMixedBarZeroDegreeTransport_pure21
#print axioms nativeKellerMixedBarZeroAug_transportTwist_zero21
#print axioms nativeKellerMixedBarExteriorTotalLeftOneHorizontalAug21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
