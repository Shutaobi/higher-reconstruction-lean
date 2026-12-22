import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightExtraSites21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightSuffixRead21
import HigherReconstruction.DiagonalKellerNativeGraphMixedRightUnaryRosterInside21
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! The inserted right unary and the old exterior-right unary
cancel under the original signed H_R. The intrinsic last-slot
phase is combined with the external-left phase after the actual
dependent append(r+1) target is transported. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightInsertedUnary_outerSign21 {O : Type*} {U : Type*} {V : Type*} {R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup R] [Module k R]
    (j d : ℤ) (o : O →ₗ[k] O) (f : U →ₗ[k] V) (r : R →ₗ[k] R) :
    twist j (TensorProduct.map o (TensorProduct.map (-(twist d f)) r)) =
      -(twist (j+d) (TensorProduct.map o (TensorProduct.map f r))) := by
  let lift := fun g : U →ₗ[k] V => TensorProduct.map o (TensorProduct.map g r)
  have ht (p : ℤ) (g : U →ₗ[k] V) : lift (twist p g)=twist p (lift g) := by
    change TensorProduct.map o (TensorProduct.map (twist p g) r) = _
    rw [nativeKellerBarTensorMap_twistLeft21 p g r,
      nativeKellerBarTensorMap_twistRight21 p o (TensorProduct.map g r)]
  have hn (g : U →ₗ[k] V) : lift (-g)= -(lift g) := by
    simpa only [twist,if_neg (show (-1 : ℤ)%2≠0 by decide)] using ht (-1) g
  have hPass : twist j (-(twist d (lift f))) = -(twist j (twist d (lift f))) := by
    by_cases hj : j%2=0
    · simp only [twist,if_pos hj]
    · simp only [twist,if_neg hj]
  calc
    _ = twist j (-(lift (twist d f))) := congrArg (twist j) (hn (twist d f))
    _ = twist j (-(twist d (lift f))) := congrArg (fun g => twist j (-g)) (ht d f)
    _ = -(twist j (twist d (lift f))) := hPass
    _ = _ := congrArg Neg.neg (DiagonalRight.twist_sum j d (lift f)).symm

private theorem totalRightInsertedUnary_normal21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    let O := (L.hom a₁ a).X j
    let R := (M.hom b b).X 0
    let d := nativeHochDeg31 I.aPrefix+I.middleDegree
    twist j (TensorProduct.map (LinearMap.id : O →ₗ[k] O)
      (TensorProduct.map (nativeKellerMixedRightUnaryRosterInside21 F b I d r) (LinearMap.id : R →ₗ[k] R))) =
      nativeKellerMixedBarExteriorRightInsertedD21 F a b I j r := by
  intro O R d
  let idO : O →ₗ[k] O := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let raw := nativeKellerMixedRightRawInsertedDInside21 F b I r
  let lift := fun (g : NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b (r+1))) =>
    TensorProduct.map idO (TensorProduct.map g idR)
  have hp : j+(d+nativeHochDeg31 I.bSuffix)=j+nativeGraphKellerCellOutDegree21 I 0 := by
    change j+((nativeHochDeg31 I.aPrefix+I.middleDegree)+nativeHochDeg31 I.bSuffix) =
      j+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)
    omega
  calc
    _ = twist j (lift (-(twist (d+nativeHochDeg31 I.bSuffix) raw))) :=
      congrArg (fun g => twist j (lift g)) (nativeKellerMixedRightUnaryRosterInside_eq21 F b I d r)
    _ = -(twist (j+(d+nativeHochDeg31 I.bSuffix)) (lift raw)) :=
      totalRightInsertedUnary_outerSign21 j (d+nativeHochDeg31 I.bSuffix) idO raw idR
    _ = _ := congrArg (fun z : ℤ => -(twist z (lift raw))) hp

theorem nativeKellerMixedBarExteriorTotalRightInsertedUnary_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let fU := nativeKellerMixedBarExteriorTotalRightInsertedUnary21 F a b n i
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let kH := nativeKellerMixedBarExteriorRightExtraIndex21 b fR.target
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    nativeKellerMixedBarExteriorTotalRead21 F a b n fU.target.inner fU.target.leftDegree fU.target.rightDegree
        (fU.linear (s x))+
      nativeKellerMixedBarExteriorTotalRead21 F a b n kH.inner kH.leftDegree kH.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b fR.target.inner fR.target.leftDegree fR.target.rightDegree
          (fR.linear x))=0 := by
  intro iH fU fR kH s
  let I := i.inner
  let I' := iH.inner
  let K := kH.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let d := nativeHochDeg31 I.aPrefix+I.middleDegree
  let U := nativeKellerSideUnaryLast21 M I.bSuffix b r d
  let e := nativeKellerSideUnaryLast_target21 M I.bSuffix b r d
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n K j 0
  let t := nativeKellerMixedBarExteriorRightInsertedD21 F a b I j r
  let s' := nativeKellerMixedBarExteriorRightExtra21 F a b I j (r+1)
  let y := s' (fR.linear x)
  let O := (L.hom i.leftEnd a).X j
  let R := (M.hom b b).X 0
  let lift := fun (g : NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b (r+1))) =>
    TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map g (LinearMap.id : R →ₗ[k] R))
  have hRead : nativeKellerMixedBarExteriorTotalRead21 F a b n fU.target.inner fU.target.leftDegree fU.target.rightDegree
      (fU.linear (s x)) =
    read ((twist j (lift (nativeKellerMixedRightUnaryRosterInside21 F b I d r))) (s x)) :=
    LinearMap.congr_fun
      (nativeKellerMixedBarExteriorTotalRightSuffixRead_cast21 F a b I' n j 0 j e U.linear) (s x)
  have hNorm : twist j (lift (nativeKellerMixedRightUnaryRosterInside21 F b I d r))=t :=
    totalRightInsertedUnary_normal21 F a b I j r
  have hCancel : t (s x)= -y :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorRightInsertedD_extra21 F a b I j r) x
  calc
    _ = read ((twist j (lift (nativeKellerMixedRightUnaryRosterInside21 F b I d r))) (s x))+read y :=
      congrArg (fun z => z+read y) hRead
    _ = read (t (s x))+read y :=
      congrArg (fun g => read (g (s x))+read y) hNorm
    _ = read (-y)+read y := congrArg (fun z => read z+read y) hCancel
    _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalRightInsertedUnary_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
