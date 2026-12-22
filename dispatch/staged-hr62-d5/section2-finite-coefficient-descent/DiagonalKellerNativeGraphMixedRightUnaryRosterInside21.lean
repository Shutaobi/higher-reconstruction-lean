import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryLast21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightVertical21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The final unary entry of the actual B roster, now identified with
the checked right split differential on the entire original inside
tensor. Transport uses its proved target shape alone; the A and P_F
slots and the actual appended exterior are unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (b : T)

private def nativeKellerMixedRightUnaryLastCast21 {x y : T} {s t : NativeHochShape31 T x y} (e : s=t) :
    nativeHochTensor31 M s →ₗ[k] nativeHochTensor31 M t := by
  cases e
  exact LinearMap.id

private theorem nativeKellerMixedRightUnaryLastCast_sig21 {x y : T} {s t : NativeHochShape31 T x y}
    (e : s=t) (X : nativeHochTensor31 M s) (Y : nativeHochTensor31 M t)
    (h : (⟨s,X⟩ : Σ J : NativeHochShape31 T x y, (nativeHochTensor31 M J : Type (max u v))) = ⟨t,Y⟩) :
    nativeKellerMixedRightUnaryLastCast21 (M:=M) e X=Y := by
  let P := (Σ J : NativeHochShape31 T x y, (nativeHochTensor31 M J : Type (max u v)))
  let U : P := ⟨s,X⟩
  have hh (V : P) (e' : U=V) :
      nativeKellerMixedRightUnaryLastCast21 (M:=M) (congrArg (fun W : P => W.1) e') X=V.2 := by
    cases e'
    rfl
  exact hh ⟨t,Y⟩ h

def nativeKellerMixedRightUnaryRosterInside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (d r : ℤ) :
    NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b (r+1)) :=
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let face := nativeKellerSideUnaryLast21 M I.bSuffix b r d
  let tr := nativeKellerMixedRightUnaryLastCast21 (M:=M)
    (nativeKellerSideUnaryLast_target21 M I.bSuffix b r d)
  TensorProduct.map (LinearMap.id : A →ₗ[k] A)
    (TensorProduct.map (LinearMap.id : P →ₗ[k] P) (tr.comp face.linear))

private theorem nativeKellerMixedRightUnaryRosterInside_pure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (d : ℤ) {r : ℤ}
    (x : nativeHochTensor31 L I.aPrefix) (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (vB : nativeHochTuple31 M I.bSuffix) (e : (M.hom b b₁).X r) :
    let W := nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) r (.nil b))
    let q := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) W
      (nativeHochTupleAppend31 I.bSuffix (.cons (z:=b₁) r (.nil b)) vB (e,PUnit.unit)))
    nativeKellerMixedRightUnaryRosterInside21 F b I d r q =
      (-(twist (d+nativeHochDeg31 I.bSuffix) (nativeKellerMixedRightRawInsertedDInside21 F b I r))) q := by
  intro W q
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let C := NativeGraphKellerCellInput21 F I
  let R := (M.hom b b₁).X (r+1)
  let idA : A →ₗ[k] A := LinearMap.id
  let idP : P →ₗ[k] P := LinearMap.id
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F I b (r+1)
  let w := nativeHochPureTensor31 (L:=M) W
    (nativeHochTupleAppend31 I.bSuffix (.cons (z:=b₁) r (.nil b)) vB (e,PUnit.unit))
  let x₀ := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix vB)
  let τ := d+nativeHochDeg31 I.bSuffix
  let de := (M.hom b b₁).d r e
  let put (e' : R) := nativeHochPureTensor31 (L:=M)
    (nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) (r+1) (.nil b)))
    (nativeHochTupleAppend31 I.bSuffix (.cons (z:=b₁) (r+1) (.nil b)) vB (e',PUnit.unit))
  let pack := E'.symm.toLinearMap.comp (TensorProduct.mk k C R x₀)
  have hp (s : R) : pack s = x ⊗ₜ[k] (z ⊗ₜ[k] put s) :=
    (congrArg E'.symm (nativeKellerMixedLastBSplit_pure21 F I x z vB s).symm).trans (E'.symm_apply_apply _)
  have h₀ : E.symm (x₀ ⊗ₜ[k] e)=q :=
    (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I x z vB e).symm).trans (E.symm_apply_apply _)
  let raw := nativeKellerMixedRightRawInsertedDInside21 F b I r
  have hr : raw q=pack de :=
    (congrArg raw h₀.symm).trans (nativeKellerMixedRightRawInsertedDInside_split21 F b I r x₀ e)
  let face := nativeKellerSideUnaryLast21 M I.bSuffix b r d
  let tr := nativeKellerMixedRightUnaryLastCast21 (M:=M)
    (nativeKellerSideUnaryLast_target21 M I.bSuffix b r d)
  let act := tr.comp face.linear
  let inner := TensorProduct.map idP act
  have hb : act w=put (-twist τ de) :=
    nativeKellerMixedRightUnaryLastCast_sig21 (M:=M) _ _ _
      (nativeKellerSideUnaryLast_tensor21 M I.bSuffix e vB d)
  have hi : inner (z ⊗ₜ[k] w)=z ⊗ₜ[k] put (-twist τ de) :=
    (TensorProduct.map_tmul idP act z w).trans (congrArg (fun t => z ⊗ₜ[k] t) hb)
  have hL : nativeKellerMixedRightUnaryRosterInside21 F b I d r q=pack (-twist τ de) :=
    ((TensorProduct.map_tmul idA inner x (z ⊗ₜ[k] w)).trans
      (congrArg (fun t => x ⊗ₜ[k] t) hi)).trans (hp _).symm
  have hR : (-(twist τ raw)) q = -twist τ (raw q) := by
    by_cases hτ : τ%2=0
    · simp only [twist,if_pos hτ,LinearMap.neg_apply]
    · simp only [twist,if_neg hτ,neg_neg]
  have hpack : pack (-twist τ de) = -twist τ (pack de) :=
    (map_neg pack _).trans (congrArg Neg.neg (twist_map pack τ de))
  exact hL.trans (hpack.trans ((congrArg (fun t => -twist τ t) hr.symm).trans hR.symm))

private theorem nativeKellerMixedRightUnaryInside_ext21 {A P B V : Type*}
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

theorem nativeKellerMixedRightUnaryRosterInside_eq21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (d r : ℤ) :
    nativeKellerMixedRightUnaryRosterInside21 F b I d r =
      -(twist (d+nativeHochDeg31 I.bSuffix) (nativeKellerMixedRightRawInsertedDInside21 F b I r)) := by
  let f := nativeKellerMixedRightUnaryRosterInside21 F b I d r
  let g := -(twist (d+nativeHochDeg31 I.bSuffix) (nativeKellerMixedRightRawInsertedDInside21 F b I r))
  change f=g
  apply nativeKellerMixedRightUnaryInside_ext21
  intro x z w
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let W := nativeHochShapeAppend31 I.bSuffix (.cons (z:=b₁) r (.nil b))
  let B := nativeHochTensor31 M W
  let enter := (TensorProduct.mk k A (P ⊗[k] B) x).comp (TensorProduct.mk k P B z)
  have h : f.comp enter=g.comp enter := by
    apply nativeHochTensor_ext31 (L:=M) W
    intro t
    obtain ⟨v,tail,hv⟩ :=
      nativeKellerOriginalTupleAppend_exists21 M I.bSuffix (.cons (z:=b₁) r (.nil b)) t
    rcases tail with ⟨e,t₀⟩
    cases t₀
    subst t
    exact nativeKellerMixedRightUnaryRosterInside_pure21 F b I d x z v e
  exact LinearMap.congr_fun h w

#print axioms nativeKellerMixedRightUnaryRosterInside21
#print axioms nativeKellerMixedRightUnaryRosterInside_eq21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
