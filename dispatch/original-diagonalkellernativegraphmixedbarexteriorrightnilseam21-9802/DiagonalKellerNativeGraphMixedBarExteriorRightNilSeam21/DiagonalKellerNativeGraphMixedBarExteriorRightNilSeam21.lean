import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightExtra21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightNilAug21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightSeam21

/-! The original P_F/B seam when the old B prefix is empty. There
is no old seam; after right insertion, its singleton uses exactly
the former B exterior arrow. The signed right extra and the actual
middle action give minus the right augmentation and section. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorRightNilSeam_roster21 {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (m r : ℤ) :
    let I : NativeGraphKellerIndex21 b₁ a₁ := ⟨c,b₁,vA,m,.nil b₁⟩
    let I' := nativeKellerMixedAppendLastB21 I b r
    let face : NativeKellerMixedInternalFace21 F I' :=
      nativeKellerMixedRightSeamFace21 F (b₂:=b₁) vA (.nil b) m r
    nativeKellerMixedRightSeamFaces21 F I = [] ∧ nativeKellerMixedRightSeamFaces21 F I' = [face] :=
  ⟨rfl,nativeKellerMixedRightSeamFaces_cons21 F (b₂:=b₁) vA (.nil b) m r⟩

private theorem nativeKellerMixedBarRightNil_tmulExt21 {O A P B R V : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R] [AddCommGroup V] [Module k V]
    (f g : (O ⊗[k] ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R)) →ₗ[k] V)
    (h : ∀ o x z y e, f (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e)) =
      g (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e))) : f=g := by
  apply TensorProduct.ext'
  intro o q
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul w e =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x yz =>
      induction yz using TensorProduct.induction_on with
      | zero => simp
      | tmul z y => exact h o x z y e
      | add h₀ h₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,TensorProduct.add_tmul,ih₀,ih₁]
    | add w₀ w₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,TensorProduct.add_tmul,ih₀,ih₁]
  | add q₀ q₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]

private theorem nativeKellerMixedBarRightNilTwist_apply21 {U V : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (d : ℤ) (g : U →ₗ[k] V) (x : U) : (twist d g) x = twist d (g x) := by
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e,LinearMap.neg_apply]

theorem nativeKellerMixedBarExteriorRightNilSeam_extra21 {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j m r : ℤ) :
    let I : NativeGraphKellerIndex21 b₁ a₁ := ⟨c,b₁,vA,m,.nil b₁⟩
    let I' := nativeKellerMixedAppendLastB21 I b r
    let J : NativeGraphKellerIndex21 b a₁ := ⟨c,b,vA,m+r,.nil b⟩
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
    let d : NativeKellerMixedBarExteriorCell21 F a b I' j 0 →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J j 0 :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₁) vA (.nil b) j m r 0
    let aug := nativeKellerMixedBarExteriorRightNilAug21 F a b vA j (rfl : m+r=m+r)
    let ins := nativeKellerMixedBarExteriorRightNilSection21 F a b vA j (m+r)
    d.comp s = -(ins.comp aug) := by
  intro I I' J s d aug ins
  let lhs := d.comp s
  let rhs := -(ins.comp aug)
  change lhs=rhs
  apply nativeKellerMixedBarRightNil_tmulExt21
  intro o x z y e
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L vA
  let P := (M.hom b₁ (F.obj c)).X m
  let B := nativeHochTensor31 M (.nil b₁)
  let R := (M.hom b b₁).X r
  let enter : B →ₗ[k] NativeKellerMixedBarExteriorCell21 F a b I j r :=
    (TensorProduct.mk k O ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R) o).comp
      (((TensorProduct.mk k (A ⊗[k] (P ⊗[k] B)) R).flip e).comp
        ((TensorProduct.mk k A (P ⊗[k] B) x).comp (TensorProduct.mk k P B z)))
  have he : lhs.comp enter=rhs.comp enter := by
    apply nativeHochTensor_ext31 (L:=M) (.nil b₁)
    intro pt
    cases pt
    let Y₀ := nativeHochPureTensor31 (L:=M) (.nil b₁) PUnit.unit
    let Y := nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit
    let p₀ := o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] Y₀)) ⊗ₜ[k] e)
    let mid := x ⊗ₜ[k] (z ⊗ₜ[k] (e ⊗ₜ[k] Y))
    let q := o ⊗ₜ[k] (mid ⊗ₜ[k] M.id b)
    let z' := times F (A:=Sum.inr b) (B:=Sum.inr b₁) (C:=Sum.inl c) (rfl : m+r=m+r) z e
    let P' := (M.hom b (F.obj c)).X (m+r)
    let pack := ins.comp ((TensorProduct.mk k O (A ⊗[k] P') o).comp (TensorProduct.mk k A P' x))
    let idO : O →ₗ[k] O := LinearMap.id
    let idR : (M.hom b b).X 0 →ₗ[k] (M.hom b b).X 0 := LinearMap.id
    let rawS := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
    let act := (nativeKellerMixedRightSeamFace21 F (b₂:=b₁) vA (.nil b) m r).linear
    let tail := TensorProduct.map act idR
    let rawD := TensorProduct.map idO tail
    let da := nativeHochDeg31 vA
    let σ := j+nativeGraphKellerCellOutDegree21 I 0
    let z₀ := twist da (twist m z')
    have ha : act mid = x ⊗ₜ[k] (z₀ ⊗ₜ[k] Y) :=
      nativeKellerMixedRightTensorAction_tmul21 F vA (.nil b) x z e Y
    have ht : tail (mid ⊗ₜ[k] M.id b)=(x ⊗ₜ[k] (z₀ ⊗ₜ[k] Y)) ⊗ₜ[k] M.id b :=
      (TensorProduct.map_tmul act idR mid (M.id b)).trans
        (congrArg (fun t => t ⊗ₜ[k] M.id b) ha)
    have hq : rawD q=pack z₀ :=
      ((TensorProduct.map_tmul idO tail o (mid ⊗ₜ[k] M.id b)).trans
        (congrArg (fun t => o ⊗ₜ[k] t) ht)).trans
          (nativeKellerMixedBarExteriorRightNilSection_pure21 F a b vA j (m+r) o x z₀).symm
    have hS : rawS p₀=q := nativeKellerMixedBarExteriorRightRawExtra_pure21 F a b I j r o x z PUnit.unit e
    have hI : ins (aug p₀)=pack z' := congrArg ins
      (nativeKellerMixedBarExteriorRightNilAug_pure21 F a b vA j (rfl : m+r=m+r) o x z e)
    have hd : j+(da+m)=σ := by
      change j+(nativeHochDeg31 vA+m)=j+(((nativeHochDeg31 vA+(m+0))+0))
      omega
    have hp : twist j z₀=twist σ z' := by
      calc
        _ = twist j (twist (da+m) z') :=
          congrArg (twist j) (DiagonalRight.twist_sum da m z').symm
        _ = twist (j+(da+m)) z' := (DiagonalRight.twist_sum j (da+m) z').symm
        _ = _ := congrArg (fun n : ℤ => twist n z') hd
    have hraw : d (rawS p₀)=twist σ (ins (aug p₀)) := by
      calc
        _ = d q := congrArg d hS
        _ = twist j (rawD q) := nativeKellerMixedBarRightNilTwist_apply21 j rawD q
        _ = twist j (pack z₀) := congrArg (twist j) hq
        _ = pack (twist j z₀) := (twist_map pack j z₀).symm
        _ = pack (twist σ z') := congrArg pack hp
        _ = twist σ (pack z') := twist_map pack σ z'
        _ = _ := congrArg (twist σ) hI.symm
    change d ((-(twist σ rawS)) p₀)=-(ins (aug p₀))
    by_cases hσ : σ%2=0
    · rw [show twist σ rawS=rawS by simp only [twist,if_pos hσ]]
      change d (-(rawS p₀))=_
      exact (map_neg d (rawS p₀)).trans (congrArg Neg.neg
        (hraw.trans (by simp only [twist,if_pos hσ])))
    · rw [show twist σ rawS=-rawS by simp only [twist,if_neg hσ],neg_neg]
      simpa only [twist,if_neg hσ] using hraw
  exact LinearMap.congr_fun he y

#print axioms nativeKellerMixedBarExteriorRightNilSeam_roster21
#print axioms nativeKellerMixedBarExteriorRightNilSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
