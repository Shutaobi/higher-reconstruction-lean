import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightInheritedMiddle21

/-! Every original A face persists unchanged at the same place
when H_R appends a B letter. The actual LastBSplit inherited map
acts on the original A tensor, not on the appended arrow. Thus
both literal A unary and A pair rosters cancel after evaluation
in the one original grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightInheritedA_pure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (C : NativeKellerBarSideFace21 L I.aPrefix) (r : ℤ)
    (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (v : nativeHochTuple31 M I.bSuffix) (e : (M.hom b b₁).X r) :
    let f := nativeKellerMixedInternalFaceFromA21 F I C
    let I' := nativeKellerMixedAppendLastB21 I b r
    let W := NativeHochShape31.cons (z:=b₁) r (.nil b)
    let u := nativeHochPureTensor31 (L:=M) I'.bSuffix (nativeHochTupleAppend31 I.bSuffix W v (e,PUnit.unit))
    let q := x ⊗ₜ[k] (z ⊗ₜ[k] u)
    (nativeKellerMixedInternalFaceFromA21 F I' C).linear q =
      nativeKellerMixedRightInheritedInside21 F b I f r q := by
  intro f I' W u q
  let K := f.target
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F K b r
  let old := nativeHochPureTensor31 (L:=M) I.bSuffix v
  let x₀ := x ⊗ₜ[k] (z ⊗ₜ[k] old)
  let x₁ := C.linear x ⊗ₜ[k] (z ⊗ₜ[k] old)
  let y := C.linear x ⊗ₜ[k] (z ⊗ₜ[k] u)
  have h₀ : E.symm (x₀ ⊗ₜ[k] e)=q :=
    (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I x z v e).symm).trans (E.symm_apply_apply _)
  have h₁ : E'.symm (x₁ ⊗ₜ[k] e)=y :=
    (congrArg E'.symm (nativeKellerMixedLastBSplit_pure21 F K (C.linear x) z v e).symm).trans (E'.symm_apply_apply _)
  have hf : f.linear x₀=x₁ := TensorProduct.map_tmul C.linear LinearMap.id x (z ⊗ₜ[k] old)
  have hL : (nativeKellerMixedInternalFaceFromA21 F I' C).linear q=y :=
    TensorProduct.map_tmul C.linear LinearMap.id x (z ⊗ₜ[k] u)
  let g := nativeKellerMixedRightInheritedInside21 F b I f r
  have hR : g q=y :=
    (congrArg g h₀.symm).trans ((nativeKellerMixedRightInheritedInside_split21 F b I f r x₀ e).trans
      ((congrArg (fun w => E'.symm (w ⊗ₜ[k] e)) hf).trans h₁))
  exact hL.trans hR.symm

private theorem totalRightInheritedA_inside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (C : NativeKellerBarSideFace21 L I.aPrefix) (r : ℤ) :
    let f := nativeKellerMixedInternalFaceFromA21 F I C
    let I' := nativeKellerMixedAppendLastB21 I b r
    (nativeKellerMixedInternalFaceFromA21 F I' C).linear =
      nativeKellerMixedRightInheritedInside21 F b I f r := by
  intro f I'
  let f' := (nativeKellerMixedInternalFaceFromA21 F I' C).linear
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
      exact totalRightInheritedA_pure21 F b I C r x z v e
    exact LinearMap.congr_fun h w
  | add t t' ht ht' => simp only [TensorProduct.tmul_add,map_add,ht,ht']

theorem nativeKellerMixedBarExteriorTotalRightInheritedASector_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let liftA := fun (d : ℤ) (k₀ : NativeKellerMixedBarExteriorIndex21 S T d) (A : NativeKellerBarSideFace21 L k₀.inner.aPrefix) =>
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b d k₀ (nativeKellerMixedInternalFaceFromA21 F k₀.inner A)
    let au := nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix 0
    let am := nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((((au.map (liftA (n-1) iH)).map evalAfter).sum)+(((au.map (liftA n i)).map evalBefore).sum)=0) ∧
    ((((am.map (liftA (n-1) iH)).map evalAfter).sum)+(((am.map (liftA n i)).map evalBefore).sum)=0) := by
  intro iH s liftA au am evalAfter evalBefore
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let g₁ := fun A : NativeKellerBarSideFace21 L I.aPrefix => evalAfter (liftA (n-1) iH A)
  let g₀ := fun A : NativeKellerBarSideFace21 L I.aPrefix => evalBefore (liftA n i A)
  have hTerm (A : NativeKellerBarSideFace21 L I.aPrefix) : g₁ A= -(g₀ A) := by
    let f₀ := liftA n i A
    let f₁ := liftA (n-1) iH A
    let J := nativeKellerMixedInternalFaceFromA21 F I A
    let J' := nativeKellerMixedAppendLastB21 J.target b r
    let O := (L.hom i.leftEnd a).X j
    let R := (M.hom b b).X 0
    let lift := fun (g : NativeGraphKellerCellInput21 F iH.inner →ₗ[k] NativeGraphKellerCellInput21 F J') =>
      twist j (TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map g (LinearMap.id : R →ₗ[k] R)))
    let d := twist j (nativeKellerMixedBarExteriorRightInherited21 F a b I J j r)
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' j 0
    let y := nativeKellerMixedBarExteriorRightExtra21 F a b J.target j r (f₀.linear x)
    have hNew : f₁.linear (s x)=d (s x) :=
      congrArg (fun g => lift g (s x)) (totalRightInheritedA_inside21 F b I A r)
    have hSign : d (s x)= -y :=
      LinearMap.congr_fun (nativeKellerMixedBarExteriorRightInherited_twist_extra21 F a b I J j r j) x
    exact (congrArg read (hNew.trans hSign)).trans (map_neg read y)
  have hSum (ls : List (NativeKellerBarSideFace21 L I.aPrefix)) :
      (ls.map g₁).sum= -((ls.map g₀).sum) := by
    induction ls with
    | nil => simp only [List.map_nil,List.sum_nil,neg_zero]
    | cons A ls ih =>
      change g₁ A+(ls.map g₁).sum= -(g₀ A+(ls.map g₀).sum)
      calc
        _ = -g₀ A + -(ls.map g₀).sum := congrArg₂ (fun x y => x+y) (hTerm A) ih
        _ = -(ls.map g₀).sum + -g₀ A := add_comm _ _
        _ = _ := (neg_add_rev _ _).symm
  have hCancel (ls : List (NativeKellerBarSideFace21 L I.aPrefix)) :
      (ls.map g₁).sum+(ls.map g₀).sum=0 :=
    (congrArg (fun z => z+(ls.map g₀).sum) (hSum ls)).trans (neg_add_cancel _)
  constructor
  · simpa only [List.map_map] using hCancel au
  · simpa only [List.map_map] using hCancel am

#print axioms nativeKellerMixedBarExteriorTotalRightInheritedASector_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
