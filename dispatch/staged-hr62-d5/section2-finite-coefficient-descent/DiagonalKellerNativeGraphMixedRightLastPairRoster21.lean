import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightLastPair21
import HigherReconstruction.DiagonalKellerNativeHochBarSideNestedLastPair21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! Identify the original actual B-merge occurrence with the
LastBSplit realization. The target transport changes only the
shape proof for the merged B tensor; A and the unsuspended P_F
remain exactly the original factors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (b : T)

private def nativeKellerMixedRightLastPairCast21 {x y : T} {s t : NativeHochShape31 T x y} (e : s=t) :
    nativeHochTensor31 M s →ₗ[k] nativeHochTensor31 M t := by
  cases e
  exact LinearMap.id

private theorem nativeKellerMixedRightLastPairCast_sig21 {x y : T} {s t : NativeHochShape31 T x y}
    (e : s=t) (X : nativeHochTensor31 M s) (Y : nativeHochTensor31 M t)
    (h : (⟨s,X⟩ : Σ J : NativeHochShape31 T x y, (nativeHochTensor31 M J : Type (max u v))) = ⟨t,Y⟩) :
    nativeKellerMixedRightLastPairCast21 (M:=M) e X=Y := by
  let P := (Σ J : NativeHochShape31 T x y, (nativeHochTensor31 M J : Type (max u v)))
  let U : P := ⟨s,X⟩
  have hh (V : P) (e' : U=V) :
      nativeKellerMixedRightLastPairCast21 (M:=M) (congrArg (fun W : P => W.1) e') X=V.2 := by
    cases e'
    rfl
  exact hh ⟨t,Y⟩ h

def nativeKellerMixedRightLastPairRosterInside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (d p r : ℤ) :
    NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 (nativeKellerMixedAppendLastB21 I b₀ p) b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b (p+r)) :=
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let J := nativeKellerSideNestedLastPairSite21 (x:=b) (b₀:=b₀) I.bSuffix p r
  let face := nativeKellerSidePairFace21 M J d
  let transport := nativeKellerMixedRightLastPairCast21 (M:=M)
    (nativeKellerSideNestedLastPair_target21 M (x:=b) (b₀:=b₀) I.bSuffix p r d)
  TensorProduct.map (LinearMap.id : A →ₗ[k] A)
    (TensorProduct.map (LinearMap.id : P →ₗ[k] P) (transport.comp face.linear))

private theorem nativeKellerMixedRightLastPairRosterPure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (d : ℤ) {p r : ℤ}
    (x : nativeHochTensor31 L I.aPrefix) (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (vB : nativeHochTuple31 M I.bSuffix) (y : (M.hom b₀ b₁).X p) (e : (M.hom b b₀).X r) :
    let W := nativeKellerSideNestedLastPairShape21 (x:=b) (b₀:=b₀) I.bSuffix p r
    let q := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) W
      (nativeKellerSideNestedLastPairTuple21 M I.bSuffix vB y e))
    nativeKellerMixedRightLastPairRosterInside21 F b I b₀ d p r q =
      (twist (d+nativeHochDeg31 I.bSuffix+(p-1)) (nativeKellerMixedRightLastPairInside21 F b I b₀ p r)) q := by
  intro W q
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let C := NativeGraphKellerCellInput21 F I
  let R := (M.hom b b₁).X (p+r)
  let idA : A →ₗ[k] A := LinearMap.id
  let idP : P →ₗ[k] P := LinearMap.id
  let E₀ := nativeKellerMixedLastBSplit21 F I b₀ p
  let E₁ := nativeKellerMixedLastBSplit21 F (nativeKellerMixedAppendLastB21 I b₀ p) b r
  let E₂ := nativeKellerMixedLastBSplit21 F I b (p+r)
  let w := nativeHochPureTensor31 (L:=M) W (nativeKellerSideNestedLastPairTuple21 M I.bSuffix vB y e)
  let k₀ := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix vB)
  let W₀ := nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) p (.nil b₀))
  let v₀ := nativeHochTupleAppend31 I.bSuffix (.cons (z:=b₁) p (.nil b₀)) vB (y,PUnit.unit)
  let k₁ := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) W₀ v₀)
  let μ := M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) y e
  let τ := d+nativeHochDeg31 I.bSuffix+(p-1)
  let put (z' : R) := nativeHochPureTensor31 (L:=M)
    (nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) (p+r) (.nil b)))
    (nativeHochTupleAppend31 I.bSuffix (.cons (z:=b₁) (p+r) (.nil b)) vB (z',PUnit.unit))
  let pack := E₂.symm.toLinearMap.comp (TensorProduct.mk k C R k₀)
  have hp (s : R) : pack s = x ⊗ₜ[k] (z ⊗ₜ[k] put s) :=
    (congrArg E₂.symm (nativeKellerMixedLastBSplit_pure21 F I x z vB s).symm).trans (E₂.symm_apply_apply _)
  have h₀ : E₀.symm (k₀ ⊗ₜ[k] y)=k₁ :=
    (congrArg E₀.symm (nativeKellerMixedLastBSplit_pure21 F I x z vB y).symm).trans (E₀.symm_apply_apply _)
  have h₁ : E₁.symm (k₁ ⊗ₜ[k] e)=q :=
    (congrArg E₁.symm (nativeKellerMixedLastBSplit_pure21 F
      (nativeKellerMixedAppendLastB21 I b₀ p) x z v₀ e).symm).trans (E₁.symm_apply_apply _)
  let raw := nativeKellerMixedRightLastPairInside21 F b I b₀ p r
  have hr : raw q=pack μ :=
    (congrArg raw (((congrArg (fun t => E₁.symm (t ⊗ₜ[k] e)) h₀).trans h₁).symm)).trans
      (nativeKellerMixedRightLastPairInside_split21 F b I b₀ k₀ y e)
  let site := nativeKellerSideNestedLastPairSite21 (x:=b) (b₀:=b₀) I.bSuffix p r
  let face := nativeKellerSidePairFace21 M site d
  let transport := nativeKellerMixedRightLastPairCast21 (M:=M)
    (nativeKellerSideNestedLastPair_target21 M (x:=b) (b₀:=b₀) I.bSuffix p r d)
  let act := transport.comp face.linear
  let inner := TensorProduct.map idP act
  have hb : act w=put (twist τ μ) :=
    nativeKellerMixedRightLastPairCast_sig21 (M:=M) _ _ _
      (nativeKellerSideNestedLastPair_tensor21 M I.bSuffix vB y e d)
  have hi : inner (z ⊗ₜ[k] w)=z ⊗ₜ[k] put (twist τ μ) :=
    (TensorProduct.map_tmul idP act z w).trans (congrArg (fun t => z ⊗ₜ[k] t) hb)
  have hL : nativeKellerMixedRightLastPairRosterInside21 F b I b₀ d p r q=pack (twist τ μ) :=
    ((TensorProduct.map_tmul idA inner x (z ⊗ₜ[k] w)).trans
      (congrArg (fun t => x ⊗ₜ[k] t) hi)).trans (hp _).symm
  have hR : (twist τ raw) q = twist τ (raw q) := by
    by_cases hτ : τ%2=0
    · simp only [twist,if_pos hτ]
    · simp only [twist,if_neg hτ,LinearMap.neg_apply]
  exact hL.trans ((twist_map pack τ μ).trans ((congrArg (twist τ) hr.symm).trans hR.symm))

private theorem nativeKellerMixedRightLastPairInside_ext21 {A P B V : Type*}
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

theorem nativeKellerMixedRightLastPairRosterInside_eq21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (d p r : ℤ) :
    nativeKellerMixedRightLastPairRosterInside21 F b I b₀ d p r =
      twist (d+nativeHochDeg31 I.bSuffix+(p-1)) (nativeKellerMixedRightLastPairInside21 F b I b₀ p r) := by
  let f := nativeKellerMixedRightLastPairRosterInside21 F b I b₀ d p r
  let g := twist (d+nativeHochDeg31 I.bSuffix+(p-1)) (nativeKellerMixedRightLastPairInside21 F b I b₀ p r)
  change f=g
  apply nativeKellerMixedRightLastPairInside_ext21
  intro x z w
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let W := nativeKellerSideNestedLastPairShape21 (x:=b) (b₀:=b₀) I.bSuffix p r
  let B := nativeHochTensor31 M W
  let enter := (TensorProduct.mk k A (P ⊗[k] B) x).comp (TensorProduct.mk k P B z)
  have h : f.comp enter=g.comp enter := by
    apply nativeHochTensor_ext31 (L:=M) W
    intro t
    let W₀ := nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) p (.nil b₀))
    obtain ⟨v₀,v₁,ht⟩ := nativeKellerOriginalTupleAppend_exists21 M W₀ (.cons (z:=b₀) r (.nil b)) t
    rcases v₁ with ⟨e,tail₁⟩
    cases tail₁
    obtain ⟨v,l,hv⟩ := nativeKellerOriginalTupleAppend_exists21 M I.bSuffix (.cons (z:=b₁) p (.nil b₀)) v₀
    rcases l with ⟨y,tail₀⟩
    cases tail₀
    subst v₀
    subst t
    exact nativeKellerMixedRightLastPairRosterPure21 F b I b₀ d x z v y e
  exact LinearMap.congr_fun h w

#print axioms nativeKellerMixedRightLastPairRosterInside21
#print axioms nativeKellerMixedRightLastPairRosterInside_eq21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
