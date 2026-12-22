import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The literal unsuspended P_F unary persists when H_R appends the
old right exterior. The original middle differential leaves the
appended last letter alone, so it is exactly the native inherited
map. The right-extra sign changes because the old inside degree
rises by one, not because the exterior-left phase changes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightInherited_twist_comp21 {X : Type*} {X' : Type*} {Y : Type*} {Y' : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
    [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
    (d : ℤ) (s : X →ₗ[k] X') (s' : Y →ₗ[k] Y') (f : X →ₗ[k] Y) (g : X' →ₗ[k] Y')
    (h : g.comp s= -(s'.comp f)) : (twist d g).comp s= -(s'.comp (twist d f)) := by
  apply LinearMap.ext
  intro x
  have hx : g (s x)= -(s' (f x)) := LinearMap.congr_fun h x
  change (twist d g) (s x)= -(s' ((twist d f) x))
  by_cases hd : d%2=0
  · simp only [twist,if_pos hd]
    exact hx
  · simp only [twist,if_neg hd,LinearMap.neg_apply,map_neg,neg_neg]
    exact (congrArg Neg.neg hx).trans (neg_neg _)

theorem nativeKellerMixedBarExteriorRightInherited_twist_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r d : ℤ) :
    (twist d (nativeKellerMixedBarExteriorRightInherited21 F a b I J j r)).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) =
    -((nativeKellerMixedBarExteriorRightExtra21 F a b J.target j r).comp
      (twist d (nativeKellerMixedBarExteriorCarryInside21 F a b I J j r))) :=
  totalRightInherited_twist_comp21 d _ _ _ _
    (nativeKellerMixedBarExteriorRightInherited_extra21 F a b I J j r)

private theorem totalRightInheritedMiddle_pure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (r : ℤ)
    (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (v : nativeHochTuple31 M I.bSuffix) (e : (M.hom b b₁).X r) :
    let f := nativeKellerMixedInternalFaceMiddleD21 F I
    let I' := nativeKellerMixedAppendLastB21 I b r
    let W := NativeHochShape31.cons (z:=b₁) r (.nil b)
    let u := nativeHochPureTensor31 (L:=M) I'.bSuffix (nativeHochTupleAppend31 I.bSuffix W v (e,PUnit.unit))
    let q := x ⊗ₜ[k] (z ⊗ₜ[k] u)
    (nativeKellerMixedInternalFaceMiddleD21 F I').linear q =
      nativeKellerMixedRightInheritedInside21 F b I f r q := by
  intro f I' W u q
  let K := f.target
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F K b r
  let old := nativeHochPureTensor31 (L:=M) I.bSuffix v
  let z' := twist (nativeHochDeg31 I.aPrefix) ((M.hom I.cutB (F.obj I.cutA)).d I.middleDegree z)
  let x₀ := x ⊗ₜ[k] (z ⊗ₜ[k] old)
  let x₁ := x ⊗ₜ[k] (z' ⊗ₜ[k] old)
  let y := x ⊗ₜ[k] (z' ⊗ₜ[k] u)
  have h₀ : E.symm (x₀ ⊗ₜ[k] e)=q :=
    (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I x z v e).symm).trans (E.symm_apply_apply _)
  have h₁ : E'.symm (x₁ ⊗ₜ[k] e)=y :=
    (congrArg E'.symm (nativeKellerMixedLastBSplit_pure21 F K x z' v e).symm).trans (E'.symm_apply_apply _)
  have hf : f.linear x₀=x₁ :=
    nativeKellerMixedMiddleTensorD_pure21 F I.aPrefix I.bSuffix x z old
  let g := nativeKellerMixedRightInheritedInside21 F b I f r
  have hR : g q=y :=
    (congrArg g h₀.symm).trans ((nativeKellerMixedRightInheritedInside_split21 F b I f r x₀ e).trans
      ((congrArg (fun w => E'.symm (w ⊗ₜ[k] e)) hf).trans h₁))
  exact (nativeKellerMixedMiddleTensorD_pure21 F I'.aPrefix I'.bSuffix x z u).trans hR.symm

private theorem totalRightInheritedMiddle_inside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (r : ℤ) :
    let f := nativeKellerMixedInternalFaceMiddleD21 F I
    let I' := nativeKellerMixedAppendLastB21 I b r
    (nativeKellerMixedInternalFaceMiddleD21 F I').linear =
      nativeKellerMixedRightInheritedInside21 F b I f r := by
  intro f I'
  let f' := (nativeKellerMixedInternalFaceMiddleD21 F I').linear
  let g := nativeKellerMixedRightInheritedInside21 F b I f r
  change f'=g
  apply TensorProduct.ext'
  intro x t
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero,map_zero]
  | tmul z w =>
    let A := nativeHochTensor31 L I.aPrefix
    let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
    let B := nativeHochTensor31 M I'.bSuffix
    let put := (TensorProduct.mk k A (P ⊗[k] B) x).comp (TensorProduct.mk k P B z)
    have h : f'.comp put=g.comp put := by
      apply nativeHochTensor_ext31 (L:=M) I'.bSuffix
      intro u
      obtain ⟨v,w,hw⟩ := nativeKellerOriginalTupleAppend_exists21 M I.bSuffix (.cons (z:=b₁) r (.nil b)) u
      rcases w with ⟨e,q⟩
      cases q
      subst u
      exact totalRightInheritedMiddle_pure21 F b I r x z v e
    exact LinearMap.congr_fun h w
  | add t t' ht ht' => simp only [TensorProduct.tmul_add,map_add,ht,ht']

theorem nativeKellerMixedBarExteriorTotalRightInheritedMiddle_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let f₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedInternalFaceMiddleD21 F i.inner)
    let f₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
      (nativeKellerMixedInternalFaceMiddleD21 F iH.inner)
    let iB := nativeKellerMixedBarExteriorRightExtraIndex21 b f₀.target
    nativeKellerMixedBarExteriorTotalRead21 F a b n f₁.target.inner f₁.target.leftDegree f₁.target.rightDegree
      (f₁.linear (s x))+
    nativeKellerMixedBarExteriorTotalRead21 F a b n iB.inner iB.leftDegree iB.rightDegree
      (nativeKellerMixedBarExteriorRightExtra21 F a b f₀.target.inner f₀.target.leftDegree f₀.target.rightDegree
        (f₀.linear x))=0 := by
  intro iH s f₀ f₁ iB
  let I := i.inner
  let J := nativeKellerMixedInternalFaceMiddleD21 F I
  let j := i.leftDegree
  let r := i.rightDegree
  let O := (L.hom i.leftEnd a).X j
  let R := (M.hom b b).X 0
  let lift := fun (g : NativeGraphKellerCellInput21 F iH.inner →ₗ[k] NativeGraphKellerCellInput21 F iB.inner) =>
    twist j (TensorProduct.map (LinearMap.id : O →ₗ[k] O)
      (TensorProduct.map g (LinearMap.id : R →ₗ[k] R)))
  let d := twist j (nativeKellerMixedBarExteriorRightInherited21 F a b I J j r)
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n iB.inner j 0
  let y := nativeKellerMixedBarExteriorRightExtra21 F a b J.target j r (f₀.linear x)
  have hNew : f₁.linear (s x)=d (s x) :=
    congrArg (fun g => lift g (s x)) (totalRightInheritedMiddle_inside21 F b I r)
  have hSign : d (s x)= -y :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorRightInherited_twist_extra21 F a b I J j r j) x
  change read (f₁.linear (s x))+read y=0
  calc
    _ = read (-y)+read y := congrArg (fun z => read z+read y) (hNew.trans hSign)
    _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorRightInherited_twist_extra21
#print axioms nativeKellerMixedBarExteriorTotalRightInheritedMiddle_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
