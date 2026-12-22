import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightLastPair21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightExtra21

/-! The last pair created by right insertion is opposite to right
insertion after the old signed exterior face. Both terms land
in the same original cell, with the exact degree p+r arrow.
This concerns only the terminating pair for an old nonempty B. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedRightLastPairTriple_ext21 {O C R V : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup C] [Module k C]
    [AddCommGroup R] [Module k R] [AddCommGroup V] [Module k V]
    (f g : (O ⊗[k] (C ⊗[k] R)) →ₗ[k] V)
    (h : ∀ o x e, f (o ⊗ₜ[k] (x ⊗ₜ[k] e)) = g (o ⊗ₜ[k] (x ⊗ₜ[k] e))) : f=g := by
  apply TensorProduct.ext'
  intro o z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x e => exact h o x e
  | add z₀ z₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]

theorem nativeKellerMixedBarExteriorRightRawLastPair_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    (nativeKellerMixedBarExteriorRightRawLastPair21 F a b I b₀ j p r).comp
      (nativeKellerMixedBarExteriorRightRawExtra21 F a b J j r) =
    (nativeKellerMixedBarExteriorRightRawExtra21 F a b I j (p+r)).comp
      (nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)) := by
  intro J
  let S₀ := nativeKellerMixedBarExteriorRightRawExtra21 F a b J j r
  let S₁ := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j (p+r)
  let D₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
  let D₁ := nativeKellerMixedBarExteriorRightRawLastPair21 F a b I b₀ j p r
  let lhs := D₁.comp S₀
  let rhs := S₁.comp D₀
  change lhs=rhs
  apply nativeKellerMixedRightLastPairTriple_ext21
  intro o w e
  let E := nativeKellerMixedLastBSplit21 F I b₀ p
  let O := (L.hom a₁ a).X j
  let C := NativeGraphKellerCellInput21 F J
  let R := (M.hom b b₀).X r
  let enter := (TensorProduct.mk k O (C ⊗[k] R) o).comp
    (((TensorProduct.mk k C R).flip e).comp E.symm.toLinearMap)
  have hE : lhs.comp enter=rhs.comp enter := by
    apply TensorProduct.ext'
    intro x y
    let z := M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) y e
    let q := o ⊗ₜ[k] ((E.symm (x ⊗ₜ[k] y)) ⊗ₜ[k] e)
    let u := o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b (p+r)).symm (x ⊗ₜ[k] z)) ⊗ₜ[k] M.id b)
    have hf : D₁ (S₀ q)=u :=
      (congrArg D₁ (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b J j r o (E.symm (x ⊗ₜ[k] y)) e)).trans
        (nativeKellerMixedBarExteriorRightRawLastPair_split21 F a b I b₀ j o x y e (M.id b))
    have hg : S₁ (D₀ q)=u :=
      (congrArg S₁ (nativeKellerMixedBarExteriorRightRawOuter_split21 F a b I b₀ j
        (rfl : p+r=p+r) o x y e)).trans
          (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j (p+r) o x z)
    change D₁ (S₀ q)=S₁ (D₀ q)
    exact hf.trans hg.symm
  have h := LinearMap.congr_fun hE (E w)
  change lhs (o ⊗ₜ[k] ((E.symm (E w)) ⊗ₜ[k] e)) = rhs (o ⊗ₜ[k] ((E.symm (E w)) ⊗ₜ[k] e)) at h
  rw [E.symm_apply_apply] at h
  exact h

private theorem nativeKellerRightLastPair_twistComp21 {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (d : ℤ) (f : V →ₗ[k] W) (g : U →ₗ[k] V) :
    (twist d f).comp (-(twist d g)) = -(f.comp g) := by
  apply LinearMap.ext
  intro x
  by_cases e : d%2=0
  · simp only [twist,if_pos e,LinearMap.comp_apply,LinearMap.neg_apply,map_neg]
  · simp only [twist,if_neg e,neg_neg,LinearMap.comp_apply,LinearMap.neg_apply]

private theorem nativeKellerRightLastPair_bothNegTwistComp21 {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (d : ℤ) (f : V →ₗ[k] W) (g : U →ₗ[k] V) :
    (-(twist d f)).comp (-(twist d g)) = f.comp g := by
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
    apply LinearMap.ext
    intro x
    change -(f (-(g x)))=f (g x)
    exact (congrArg Neg.neg (map_neg f (g x))).trans (neg_neg _)
  · simp only [twist,if_neg e,neg_neg]

theorem nativeKellerMixedBarExteriorRightLastPair_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    (nativeKellerMixedBarExteriorRightSignedLastPair21 F a b I b₀ j p r).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b J j r) =
    -((nativeKellerMixedBarExteriorRightExtra21 F a b I j (p+r)).comp
      (nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b₀ j (rfl : p+r=p+r))) := by
  intro J
  let S₀ := nativeKellerMixedBarExteriorRightRawExtra21 F a b J j r
  let S₁ := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j (p+r)
  let D₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
  let D₁ := nativeKellerMixedBarExteriorRightRawLastPair21 F a b I b₀ j p r
  let σ := j+nativeGraphKellerCellOutDegree21 J 0
  let τ := j+nativeGraphKellerCellOutDegree21 I 0
  have h : D₁.comp S₀=S₁.comp D₀ := nativeKellerMixedBarExteriorRightRawLastPair_extra21 F a b I b₀ j p r
  change (twist σ D₁).comp (-(twist σ S₀))= -((-(twist τ S₁)).comp (-(twist τ D₀)))
  calc
    _ = -(D₁.comp S₀) := nativeKellerRightLastPair_twistComp21 σ D₁ S₀
    _ = -(S₁.comp D₀) := congrArg Neg.neg h
    _ = _ := congrArg Neg.neg (nativeKellerRightLastPair_bothNegTwistComp21 τ S₁ D₀).symm

#print axioms nativeKellerMixedBarExteriorRightRawLastPair_extra21
#print axioms nativeKellerMixedBarExteriorRightLastPair_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
