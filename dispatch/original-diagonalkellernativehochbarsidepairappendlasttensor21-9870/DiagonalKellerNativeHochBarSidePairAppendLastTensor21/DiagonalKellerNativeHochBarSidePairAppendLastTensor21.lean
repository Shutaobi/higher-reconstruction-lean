import HigherReconstruction.DiagonalKellerNativeHochBarSidePairAppendLast21
import HigherReconstruction.DiagonalKellerNativeHochLastTensorSplit21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! An inherited pair acts on the same two letters with the same
prefix phase after right append. The target is the actual old fused
shape with that same append. The linear equation uses the native
LastTensorSplit and holds on the full side tensor, not a word basis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem nativeKellerSidePairAppendLast_target21 (N : Table.{u,max u v,w} k S) {b y : S}
    {s : NativeHochShape31 S b y} (J : NativeKellerSidePairSite21 s) (x : S) (r : ℤ) : ∀ d : ℤ,
    (nativeKellerSidePairFace21 N (nativeKellerSidePairSiteAppendLast21 J x r) d).target =
      nativeHochShapeAppend31 (nativeKellerSidePairFace21 N J d).target (.cons (z:=b) r (.nil x)) := by
  induction J with
  | head t p q =>
    intro d
    rfl
  | @tail y z s p J ih =>
    intro d
    let prepend : NativeHochShape31 S x y → NativeHochShape31 S x z :=
      fun t => NativeHochShape31.cons (z:=z) p t
    change prepend (nativeKellerSidePairFace21 N
      (nativeKellerSidePairSiteAppendLast21 J x r) (d+(p-1))).target =
        prepend (nativeHochShapeAppend31 (nativeKellerSidePairFace21 N J (d+(p-1))).target
          (.cons (z:=b) r (.nil x)))
    exact congrArg prepend (ih (d+(p-1)))

private theorem nativeKellerSidePairAppendLast_tuples21 (N : Table.{u,max u v,w} k S) {b y x : S}
    {s : NativeHochShape31 S b y} (J : NativeKellerSidePairSite21 s) {r : ℤ} (e : (N.hom x b).X r) :
    ∀ (d : ℤ) (t : nativeHochTuple31 N s),
    let V := NativeHochShape31.cons (z:=b) r (.nil x)
    let H := nativeKellerSidePairSiteAppendLast21 J x r
    let f := nativeKellerSidePairFace21 N J d
    let g := nativeKellerSidePairFace21 N H d
    ⟨g.target,nativeKellerSidePairTuples21 N H d (nativeHochTupleAppend31 s V t (e,PUnit.unit))⟩ =
      (⟨nativeHochShapeAppend31 f.target V,
        nativeHochTupleAppend31 f.target V (nativeKellerSidePairTuples21 N J d t) (e,PUnit.unit)⟩ :
          Σ U : NativeHochShape31 S x y, nativeHochTuple31 N U) := by
  induction J with
  | head t p q =>
    intro d v
    rfl
  | @tail y z s p J ih =>
    intro d v
    let prepend (Q : Σ U : NativeHochShape31 S x y, nativeHochTuple31 N U) :
        Σ U : NativeHochShape31 S x z, nativeHochTuple31 N U :=
      ⟨.cons (z:=z) p Q.1,((show (N.hom y z).X p from v.1),Q.2)⟩
    exact congrArg prepend (ih (d+(p-1)) v.2)

theorem nativeKellerSidePairAppendLast_tensor21 (N : Table.{u,max u v,w} k S) {b y x : S}
    {s : NativeHochShape31 S b y} (J : NativeKellerSidePairSite21 s) {r : ℤ}
    (e : (N.hom x b).X r) (d : ℤ) (t : nativeHochTuple31 N s) :
    let V := NativeHochShape31.cons (z:=b) r (.nil x)
    let H := nativeKellerSidePairSiteAppendLast21 J x r
    let f := nativeKellerSidePairFace21 N J d
    let g := nativeKellerSidePairFace21 N H d
    let q := nativeHochTupleAppend31 s V t (e,PUnit.unit)
    let U := nativeHochShapeAppend31 f.target V
    ⟨g.target,g.linear (nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 s V) q)⟩ =
      (⟨U,nativeHochPureTensor31 (L:=N) U
        (nativeHochTupleAppend31 f.target V (nativeKellerSidePairTuples21 N J d t) (e,PUnit.unit))⟩ :
        Σ W : NativeHochShape31 S x y, (nativeHochTensor31 N W : Type (max u v))) := by
  intro V H f g q U
  let put (z : nativeHochTensor31 N g.target) :
      Σ Y : NativeHochShape31 S x y, (nativeHochTensor31 N Y : Type (max u v)) := ⟨g.target,z⟩
  let tensor (z : Σ Y : NativeHochShape31 S x y, nativeHochTuple31 N Y) :
      Σ Y : NativeHochShape31 S x y, (nativeHochTensor31 N Y : Type (max u v)) :=
    ⟨z.1,nativeHochPureTensor31 (L:=N) z.1 z.2⟩
  exact (congrArg put (nativeKellerSidePairFace_pure21 N H d q)).trans
    (congrArg tensor (nativeKellerSidePairAppendLast_tuples21 N J e d t))

private def nativeKellerSidePairAppendLastCast21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s t : NativeHochShape31 S x y} (e : s=t) :
    nativeHochTensor31 N s →ₗ[k] nativeHochTensor31 N t := by
  cases e
  exact LinearMap.id

private theorem nativeKellerSidePairAppendLastCast_sig21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s t : NativeHochShape31 S x y} (e : s=t)
    (X : nativeHochTensor31 N s) (Y : nativeHochTensor31 N t)
    (h : (⟨s,X⟩ : Σ J : NativeHochShape31 S x y, (nativeHochTensor31 N J : Type (max u v))) = ⟨t,Y⟩) :
    nativeKellerSidePairAppendLastCast21 N e X=Y := by
  let P := (Σ J : NativeHochShape31 S x y, (nativeHochTensor31 N J : Type (max u v)))
  let U : P := ⟨s,X⟩
  have hh (V : P) (e' : U=V) :
      nativeKellerSidePairAppendLastCast21 N (congrArg (fun W : P => W.1) e') X=V.2 := by
    cases e'
    rfl
  exact hh ⟨t,Y⟩ h

def nativeKellerSidePairAppendLastLinear21 (N : Table.{u,max u v,w} k S) {b y : S}
    {s : NativeHochShape31 S b y} (J : NativeKellerSidePairSite21 s) (x : S) (r d : ℤ) :
    nativeHochTensor31 N (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))) →ₗ[k]
      nativeHochTensor31 N
        (nativeHochShapeAppend31 (nativeKellerSidePairFace21 N J d).target (.cons (z:=b) r (.nil x))) :=
  (nativeKellerSidePairAppendLastCast21 N (nativeKellerSidePairAppendLast_target21 N J x r d)).comp
    (nativeKellerSidePairFace21 N (nativeKellerSidePairSiteAppendLast21 J x r) d).linear

theorem nativeKellerSidePairAppendLastLinear_split21 (N : Table.{u,max u v,w} k S) {b y : S}
    {s : NativeHochShape31 S b y} (J : NativeKellerSidePairSite21 s) (x : S) (r d : ℤ) :
    let f := nativeKellerSidePairFace21 N J d
    (nativeHochLastTensorSplit21 N f.target x r).toLinearMap.comp
      (nativeKellerSidePairAppendLastLinear21 N J x r d) =
    (TensorProduct.map f.linear (LinearMap.id : (N.hom x b).X r →ₗ[k] (N.hom x b).X r)).comp
      (nativeHochLastTensorSplit21 N s x r).toLinearMap := by
  intro f
  let V := NativeHochShape31.cons (z:=b) r (.nil x)
  let U := nativeHochShapeAppend31 s V
  let g := nativeKellerSidePairAppendLastLinear21 N J x r d
  let E := nativeHochLastTensorSplit21 N s x r
  let E' := nativeHochLastTensorSplit21 N f.target x r
  let idR : (N.hom x b).X r →ₗ[k] (N.hom x b).X r := LinearMap.id
  apply nativeHochTensor_ext31 (L:=N) U
  intro q
  obtain ⟨t,z,hq⟩ := Graph.nativeKellerOriginalTupleAppend_exists21 N s V q
  rcases z with ⟨e,z₀⟩
  cases z₀
  subst q
  let u := nativeHochPureTensor31 (L:=N) U (nativeHochTupleAppend31 s V t (e,PUnit.unit))
  let t' := nativeKellerSidePairTuples21 N J d t
  let u' := nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 f.target V)
    (nativeHochTupleAppend31 f.target V t' (e,PUnit.unit))
  have h₀ : g u=u' :=
    nativeKellerSidePairAppendLastCast_sig21 N _ _ _ (nativeKellerSidePairAppendLast_tensor21 N J e d t)
  have h₁ : E u=nativeHochPureTensor31 (L:=N) s t ⊗ₜ[k] e :=
    nativeHochLastTensorSplit_pure21 N s t e
  have h₂ : E' u'=nativeHochPureTensor31 (L:=N) f.target t' ⊗ₜ[k] e :=
    nativeHochLastTensorSplit_pure21 N f.target t' e
  have h₃ : f.linear (nativeHochPureTensor31 (L:=N) s t)=nativeHochPureTensor31 (L:=N) f.target t' :=
    nativeKellerSidePairFace_pure21 N J d t
  change E' (g u) = (TensorProduct.map f.linear idR) (E u)
  calc
    _ = E' u' := congrArg E' h₀
    _ = nativeHochPureTensor31 (L:=N) f.target t' ⊗ₜ[k] e := h₂
    _ = f.linear (nativeHochPureTensor31 (L:=N) s t) ⊗ₜ[k] e :=
      congrArg (fun z => z ⊗ₜ[k] e) h₃.symm
    _ = (TensorProduct.map f.linear idR) (nativeHochPureTensor31 (L:=N) s t ⊗ₜ[k] e) :=
      (TensorProduct.map_tmul f.linear idR _ e).symm
    _ = _ := congrArg (TensorProduct.map f.linear idR) h₁.symm

#print axioms nativeKellerSidePairAppendLast_target21
#print axioms nativeKellerSidePairAppendLast_tensor21
#print axioms nativeKellerSidePairAppendLastLinear21
#print axioms nativeKellerSidePairAppendLastLinear_split21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
