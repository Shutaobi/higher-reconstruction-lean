import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightInherited21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightSeam21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The actual nonempty P_F/B seam under the right extra degeneracy.
The old first B arrow still acts on the same P_F; the appended last
arrow and both exteriors are untouched. This is independent of the
new seam that supplies the right augmentation defect when B is empty. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorRightInheritedSeam_roster21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (m p r : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩
    let U := nativeHochShapeAppend31 uB (.cons (z:=b₀) r (.nil b))
    nativeKellerMixedRightSeamFaces21 F (nativeKellerMixedAppendLastB21 I b r) =
      [nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v U m p] :=
  nativeKellerMixedRightSeamFaces_cons21 F (b₂:=b₂) v
    (nativeHochShapeAppend31 uB (.cons (z:=b₀) r (.nil b))) m p

private theorem nativeKellerMixedRightInheritedSeamInside_pure21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) {m p r : ℤ}
    (x : nativeHochTensor31 L v) (z : (M.hom b₂ (F.obj c)).X m) (g : (M.hom b₁ b₂).X p)
    (t : nativeHochTuple31 M uB) (e : (M.hom b b₀).X r) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩
    let f : NativeKellerMixedInternalFace21 F I := nativeKellerMixedRightSeamFace21 F v uB m p
    let U := nativeHochShapeAppend31 uB (.cons (z:=b₀) r (.nil b))
    let q := x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] nativeHochPureTensor31 (L:=M) U
      (nativeHochTupleAppend31 uB (.cons (z:=b₀) r (.nil b)) t (e,PUnit.unit))))
    (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v U m p).linear q =
      nativeKellerMixedRightInheritedInside21 F b I f r q := by
  intro I f U q
  let K := f.target
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F K b r
  let g' := twist (nativeHochDeg31 v) (twist m
    (M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : m+p=m+p) z g))
  let u₀ := nativeHochPureTensor31 (L:=M) uB t
  let u₁ := nativeHochPureTensor31 (L:=M) U
    (nativeHochTupleAppend31 uB (.cons (z:=b₀) r (.nil b)) t (e,PUnit.unit))
  let x₀ := x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] u₀))
  let x₁ := x ⊗ₜ[k] (g' ⊗ₜ[k] u₀)
  let y₁ := x ⊗ₜ[k] (g' ⊗ₜ[k] u₁)
  have h₀ : E.symm (x₀ ⊗ₜ[k] e)=q :=
    (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I x z (g,t) e).symm).trans (E.symm_apply_apply _)
  have h₁ : E'.symm (x₁ ⊗ₜ[k] e)=y₁ :=
    (congrArg E'.symm (nativeKellerMixedLastBSplit_pure21 F K x g' t e).symm).trans (E'.symm_apply_apply _)
  have hf : f.linear x₀=x₁ := nativeKellerMixedRightTensorAction_tmul21 F v uB x z g u₀
  let f' := nativeKellerMixedRightInheritedInside21 F b I f r
  have hR : f' q=y₁ :=
    (congrArg f' h₀.symm).trans ((nativeKellerMixedRightInheritedInside_split21 F b I f r x₀ e).trans
      ((congrArg (fun w => E'.symm (w ⊗ₜ[k] e)) hf).trans h₁))
  exact (nativeKellerMixedRightTensorAction_tmul21 F v U x z g u₁).trans hR.symm

private theorem nativeKellerMixedRightInheritedSeam_ext21 {A P G B V : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P] [AddCommGroup G] [Module k G]
    [AddCommGroup B] [Module k B] [AddCommGroup V] [Module k V]
    (f g : (A ⊗[k] (P ⊗[k] (G ⊗[k] B))) →ₗ[k] V)
    (h : ∀ x z y w, f (x ⊗ₜ[k] (z ⊗ₜ[k] (y ⊗ₜ[k] w)))=g (x ⊗ₜ[k] (z ⊗ₜ[k] (y ⊗ₜ[k] w)))) : f=g := by
  apply TensorProduct.ext'
  intro x u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y w => exact h x z y w
    | add w₀ w₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]
  | add u₀ u₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]

theorem nativeKellerMixedRightInheritedSeamInside_eq21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (m p r : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩
    let J : NativeKellerMixedInternalFace21 F I := nativeKellerMixedRightSeamFace21 F v uB m p
    let U := nativeHochShapeAppend31 uB (.cons (z:=b₀) r (.nil b))
    (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v U m p).linear =
      nativeKellerMixedRightInheritedInside21 F b I J r := by
  intro I J U
  let f := (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v U m p).linear
  let g := nativeKellerMixedRightInheritedInside21 F b I J r
  change f=g
  apply nativeKellerMixedRightInheritedSeam_ext21
  intro x z y w
  let A := nativeHochTensor31 L v
  let P := (M.hom b₂ (F.obj c)).X m
  let G := (M.hom b₁ b₂).X p
  let B := nativeHochTensor31 M U
  let put := (TensorProduct.mk k A (P ⊗[k] (G ⊗[k] B)) x).comp
    ((TensorProduct.mk k P (G ⊗[k] B) z).comp (TensorProduct.mk k G B y))
  have h : f.comp put=g.comp put := by
    apply nativeHochTensor_ext31 (L:=M) U
    intro u
    obtain ⟨t,q,ht⟩ := nativeKellerOriginalTupleAppend_exists21 M uB (.cons (z:=b₀) r (.nil b)) u
    rcases q with ⟨e,z₀⟩
    cases z₀
    subst u
    exact nativeKellerMixedRightInheritedSeamInside_pure21 F b v uB x z y t e
  exact LinearMap.congr_fun h w

theorem nativeKellerMixedBarExteriorRightInheritedSeam_extra21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (m p j r : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩
    let K : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,v,m+p,uB⟩
    let U := nativeHochShapeAppend31 uB (.cons (z:=b₀) r (.nil b))
    let d₀ : NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b K j r :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₂) v uB j m p r
    let d₁ : NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 K b r) j 0 :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₂) v U j m p 0
    d₁.comp (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) =
      -((nativeKellerMixedBarExteriorRightExtra21 F a b K j r).comp d₀) := by
  intro I K U d₀ d₁
  let J : NativeKellerMixedInternalFace21 F I := nativeKellerMixedRightSeamFace21 F v uB m p
  let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
  let s' := nativeKellerMixedBarExteriorRightExtra21 F a b K j r
  let f := nativeKellerMixedBarExteriorCarryInside21 F a b I J j r
  let f' := nativeKellerMixedBarExteriorRightInherited21 F a b I J j r
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  let wrap := fun (g : NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 K b r)) =>
    twist j (TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map g (LinearMap.id : R →ₗ[k] R)))
  have he : d₁=twist j f' :=
    congrArg wrap (nativeKellerMixedRightInheritedSeamInside_eq21 F b v uB m p r)
  have hf : f'.comp s=-(s'.comp f) :=
    nativeKellerMixedBarExteriorRightInherited_extra21 F a b I J j r
  calc
    _ = (twist j f').comp s := congrArg (fun g => g.comp s) he
    _ = _ := by
      apply LinearMap.ext
      intro x
      have hx : f' (s x)=-(s' (f x)) := LinearMap.congr_fun hf x
      change (twist j f') (s x) = -(s' ((twist j f) x))
      by_cases hj : j%2=0
      · simp only [twist,if_pos hj]
        exact hx
      · simp only [twist,if_neg hj,LinearMap.neg_apply,map_neg,neg_neg]
        exact (congrArg Neg.neg hx).trans (neg_neg _)

#print axioms nativeKellerMixedBarExteriorRightInheritedSeam_roster21
#print axioms nativeKellerMixedRightInheritedSeamInside_eq21
#print axioms nativeKellerMixedBarExteriorRightInheritedSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
