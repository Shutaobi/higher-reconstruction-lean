import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21
import HigherReconstruction.DiagonalKellerNativeHochBarSideMergePhase21

/-! The inherited A/P_F seam anticommutes with the original left extra
degeneracy. There is an actual final A arrow before and after the
insertion, and it is the same arrow acting on the same P_F slot.
This is the nonempty old A case, not the empty-prefix augmentation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedBarExteriorLastSeam_ext21 {O A P B R V : Type*}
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

theorem nativeKellerMixedBarExteriorLeftSeam_extra21 {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₂ :=
      ⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩
    let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,p+m,vB⟩
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let J' := nativeGraphKellerIndexPrepend21 a j J
    let s₀ := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let s₁ := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let d₀ : NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J j r :=
      nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA vB j p m r
    let d₁ : NativeKellerMixedBarExteriorCell21 F a b I' 0 r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J' 0 r :=
      nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) (.cons (z:=a) j vA) vB 0 p m r
    d₁.comp s₀ = -(s₁.comp d₀) := by
  intro I J I' J' s₀ s₁ d₀ d₁
  let lhs := d₁.comp s₀
  let rhs := -(s₁.comp d₀)
  change lhs=rhs
  apply nativeKellerMixedBarExteriorLastSeam_ext21
  intro o w z y e
  let O := (L.hom a₂ a).X j
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom b₁ (F.obj a₀)).X m
  let B := nativeHochTensor31 M vB
  let R := (M.hom b b₀).X r
  let enter : A →ₗ[k] NativeKellerMixedBarExteriorCell21 F a b I j r :=
    (TensorProduct.mk k O ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R) o).comp
      (((TensorProduct.mk k (A ⊗[k] (P ⊗[k] B)) R).flip e).comp
        ((TensorProduct.mk k A (P ⊗[k] B)).flip (z ⊗ₜ[k] y)))
  have he : lhs.comp enter=rhs.comp enter := by
    apply nativeHochTensor_ext31 (L:=L) I.aPrefix
    intro t
    obtain ⟨x,l,ht⟩ := nativeKellerOriginalTupleAppend_exists21 L vA (.cons (z:=a₁) p (.nil a₀)) t
    rcases l with ⟨g,seed⟩
    cases seed
    subst t
    let X₀ := nativeHochPureTensor31 (L:=L) I.aPrefix
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let X := nativeHochPureTensor31 (L:=L) vA x
    let z' := -M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
      (rfl : p+m=p+m) (F.push a₀ a₁ p g) z
    let pack := nativeKellerMixedBarExteriorMiddleAt21 F a b J' 0 r (L.id a) (o ⊗ₜ[k] X) y e
    let q := o ⊗ₜ[k] ((X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e)
    let d := j+nativeHochDeg31 vA
    have hL : d₁ (s₀ q) = pack (twist (0+nativeHochDeg31 (.cons (z:=a) j vA)) z') :=
      (congrArg d₁ (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I j r o X₀ (z ⊗ₜ[k] y) e)).trans
        (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b (.cons (z:=a) j vA) vB 0 p m r
          (L.id a) (o,x) g z y e)
    have hR : s₁ (d₀ q) = pack (twist d z') :=
      (congrArg s₁ (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b vA vB j p m r o x g z y e)).trans
        (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b J j r o X (twist d z' ⊗ₜ[k] y) e)
    have hd : 0+nativeHochDeg31 (.cons (z:=a) j vA) = d-1 := by
      change 0+(j-1+nativeHochDeg31 vA)=(j+nativeHochDeg31 vA)-1
      omega
    have hs : twist (0+nativeHochDeg31 (.cons (z:=a) j vA)) z' = -twist d z' :=
      (congrArg (fun i : ℤ => twist i z') hd).trans (nativeKellerBarSideFace_twistPred21 d z')
    change d₁ (s₀ q) = -(s₁ (d₀ q))
    exact hL.trans ((congrArg pack hs).trans
      ((map_neg pack (twist d z')).trans (congrArg Neg.neg hR.symm)))
  exact LinearMap.congr_fun he w

#print axioms nativeKellerMixedBarExteriorLeftSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
