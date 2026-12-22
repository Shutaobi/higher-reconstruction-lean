import HigherReconstruction.DiagonalKellerNativeHochBarSidePairAppendLastTensor21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightInherited21

/-! Every actual inherited B-pair occurrence, with the same ordered
endpoints and preceding degree, uses the old mixed face transported by
the original LastBSplit. This supplies its signed cancellation on the
whole exterior tensor. The separate roster equality preserves order
for the ensuing finite sum. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedRightInheritedPairRosterInside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerSidePairSite21 I.bSuffix) (d r : ℤ) :
    let f := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
    NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 f.target b r) :=
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  TensorProduct.map (LinearMap.id : A →ₗ[k] A)
    (TensorProduct.map (LinearMap.id : P →ₗ[k] P) (nativeKellerSidePairAppendLastLinear21 M J b r d))

private theorem nativeKellerMixedRightInheritedPairRosterInside_pure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerSidePairSite21 I.bSuffix) (d : ℤ) {r : ℤ}
    (x : nativeHochTensor31 L I.aPrefix) (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (t : nativeHochTuple31 M I.bSuffix) (e : (M.hom b b₁).X r) :
    let V := NativeHochShape31.cons (z:=b₁) r (.nil b)
    let U := nativeHochShapeAppend31 I.bSuffix V
    let q := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) U
      (nativeHochTupleAppend31 I.bSuffix V t (e,PUnit.unit)))
    let f := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
    nativeKellerMixedRightInheritedPairRosterInside21 F b I J d r q =
      nativeKellerMixedRightInheritedInside21 F b I f r q := by
  intro V U q f
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let R := (M.hom b b₁).X r
  let idA : A →ₗ[k] A := LinearMap.id
  let idP : P →ₗ[k] P := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let side := nativeKellerSidePairFace21 M J d
  let act := nativeKellerSidePairAppendLastLinear21 M J b r d
  let t' := nativeKellerSidePairTuples21 M J d t
  let w := nativeHochPureTensor31 (L:=M) U (nativeHochTupleAppend31 I.bSuffix V t (e,PUnit.unit))
  let w' := nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 side.target V)
    (nativeHochTupleAppend31 side.target V t' (e,PUnit.unit))
  let x₀ := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix t)
  let x₁ := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) side.target t')
  let K := f.target
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F K b r
  let T₀ := nativeHochLastTensorSplit21 M I.bSuffix b r
  let T₁ := nativeHochLastTensorSplit21 M side.target b r
  have hside := nativeKellerSidePairFace_pure21 M J d t
  have hB : act w=w' := by
    apply T₁.injective
    calc
      T₁ (act w) = TensorProduct.map side.linear idR (T₀ w) :=
        LinearMap.congr_fun (nativeKellerSidePairAppendLastLinear_split21 M J b r d) w
      _ = TensorProduct.map side.linear idR (nativeHochPureTensor31 (L:=M) I.bSuffix t ⊗ₜ[k] e) :=
        congrArg (TensorProduct.map side.linear idR) (nativeHochLastTensorSplit_pure21 M I.bSuffix t e)
      _ = side.linear (nativeHochPureTensor31 (L:=M) I.bSuffix t) ⊗ₜ[k] e :=
        TensorProduct.map_tmul side.linear idR _ e
      _ = nativeHochPureTensor31 (L:=M) side.target t' ⊗ₜ[k] e := congrArg (fun q => q ⊗ₜ[k] e) hside
      _ = T₁ w' := (nativeHochLastTensorSplit_pure21 M side.target t' e).symm
  have hBefore : f.linear x₀=x₁ := by
    change TensorProduct.map idA (TensorProduct.map idP side.linear)
        (x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix t)) =
      x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) side.target t')
    simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun y => x ⊗ₜ[k] (z ⊗ₜ[k] y)) hside
  have hAfter : nativeKellerMixedRightInheritedPairRosterInside21 F b I J d r q=
      x ⊗ₜ[k] (z ⊗ₜ[k] w') := by
    change TensorProduct.map idA (TensorProduct.map idP act) (x ⊗ₜ[k] (z ⊗ₜ[k] w)) = _
    simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun y => x ⊗ₜ[k] (z ⊗ₜ[k] y)) hB
  have h₀ : E.symm (x₀ ⊗ₜ[k] e)=q :=
    (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I x z t e).symm).trans (E.symm_apply_apply _)
  have h₁ : E'.symm (x₁ ⊗ₜ[k] e)=x ⊗ₜ[k] (z ⊗ₜ[k] w') :=
    (congrArg E'.symm (nativeKellerMixedLastBSplit_pure21 F K x z t' e).symm).trans (E'.symm_apply_apply _)
  let g := nativeKellerMixedRightInheritedInside21 F b I f r
  have hr : g q=x ⊗ₜ[k] (z ⊗ₜ[k] w') :=
    (congrArg g h₀.symm).trans ((nativeKellerMixedRightInheritedInside_split21 F b I f r x₀ e).trans
      ((congrArg (fun q => E'.symm (q ⊗ₜ[k] e)) hBefore).trans h₁))
  exact hAfter.trans hr.symm

private theorem nativeKellerMixedRightInheritedPair_ext21 {A P B V : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup V] [Module k V]
    (f g : (A ⊗[k] (P ⊗[k] B)) →ₗ[k] V)
    (h : ∀ x z w, f (x ⊗ₜ[k] (z ⊗ₜ[k] w))=g (x ⊗ₜ[k] (z ⊗ₜ[k] w))) : f=g := by
  apply TensorProduct.ext'
  intro x u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z w => exact h x z w
  | add u₀ u₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]

theorem nativeKellerMixedRightInheritedPairRosterInside_eq21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerSidePairSite21 I.bSuffix) (d r : ℤ) :
    let G := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
    nativeKellerMixedRightInheritedPairRosterInside21 F b I J d r =
      nativeKellerMixedRightInheritedInside21 F b I G r := by
  intro G
  let f := nativeKellerMixedRightInheritedPairRosterInside21 F b I J d r
  let g := nativeKellerMixedRightInheritedInside21 F b I G r
  change f=g
  apply nativeKellerMixedRightInheritedPair_ext21
  intro x z w
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let W := nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) r (.nil b))
  let B := nativeHochTensor31 M W
  let put := (TensorProduct.mk k A (P ⊗[k] B) x).comp (TensorProduct.mk k P B z)
  have h : f.comp put=g.comp put := by
    apply nativeHochTensor_ext31 (L:=M) W
    intro t
    obtain ⟨v,rhs,ht⟩ := nativeKellerOriginalTupleAppend_exists21 M I.bSuffix (.cons (z:=b₁) r (.nil b)) t
    rcases rhs with ⟨e,t₀⟩
    cases t₀
    subst t
    exact nativeKellerMixedRightInheritedPairRosterInside_pure21 F b I J d x z v e
  exact LinearMap.congr_fun h w

def nativeKellerMixedBarExteriorRightInheritedPair21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerSidePairSite21 I.bSuffix) (j r : ℤ) :
    let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    let G := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 G.target b r) j 0 :=
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedRightInheritedPairRosterInside21 F b I J d r) (LinearMap.id : R →ₗ[k] R))

theorem nativeKellerMixedBarExteriorRightInheritedPair_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerSidePairSite21 I.bSuffix) (j r : ℤ) :
    let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    let G := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
    (nativeKellerMixedBarExteriorRightInheritedPair21 F a b I J j r).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) =
    -((nativeKellerMixedBarExteriorRightExtra21 F a b G.target j r).comp
      (nativeKellerMixedBarExteriorCarryInside21 F a b I G j r)) := by
  intro d G
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  let wrap := fun (f : NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 G.target b r)) =>
    TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map f (LinearMap.id : R →ₗ[k] R))
  let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
  have h : nativeKellerMixedBarExteriorRightInheritedPair21 F a b I J j r =
      nativeKellerMixedBarExteriorRightInherited21 F a b I G j r :=
    congrArg wrap (nativeKellerMixedRightInheritedPairRosterInside_eq21 F b I J d r)
  exact (congrArg (fun f => f.comp s) h).trans
    (nativeKellerMixedBarExteriorRightInherited_extra21 F a b I G j r)

#print axioms nativeKellerMixedRightInheritedPairRosterInside21
#print axioms nativeKellerMixedRightInheritedPairRosterInside_eq21
#print axioms nativeKellerMixedBarExteriorRightInheritedPair21
#print axioms nativeKellerMixedBarExteriorRightInheritedPair_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
