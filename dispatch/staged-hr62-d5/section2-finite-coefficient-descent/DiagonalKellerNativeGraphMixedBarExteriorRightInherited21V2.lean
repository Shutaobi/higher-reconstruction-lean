import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightExtra21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedUnaryFaces21

/-! Naturality of right insertion for an actual degree-one mixed
internal face and its LastBSplit extension. The old face determines
the target and the sign; no assertion is made that an appended
roster term is this extension until its separate roster read. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedRightInheritedInside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerMixedInternalFace21 F I) (r : ℤ) :
    NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 J.target b r) :=
  let R := (M.hom b b₁).X r
  (nativeKellerMixedLastBSplit21 F J.target b r).symm.toLinearMap.comp
    ((TensorProduct.map J.linear (LinearMap.id : R →ₗ[k] R)).comp
      (nativeKellerMixedLastBSplit21 F I b r).toLinearMap)

theorem nativeKellerMixedRightInheritedInside_split21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerMixedInternalFace21 F I) (r : ℤ)
    (x : NativeGraphKellerCellInput21 F I) (e : (M.hom b b₁).X r) :
    nativeKellerMixedRightInheritedInside21 F b I J r
        ((nativeKellerMixedLastBSplit21 F I b r).symm (x ⊗ₜ[k] e)) =
      (nativeKellerMixedLastBSplit21 F J.target b r).symm (J.linear x ⊗ₜ[k] e) := by
  let R := (M.hom b b₁).X r
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F J.target b r
  change E'.symm (TensorProduct.map J.linear (LinearMap.id : R →ₗ[k] R) (E (E.symm (x ⊗ₜ[k] e)))) =
    E'.symm (J.linear x ⊗ₜ[k] e)
  rw [LinearEquiv.apply_symm_apply,TensorProduct.map_tmul,LinearMap.id_apply]

def nativeKellerMixedBarExteriorCarryInside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b J.target j r :=
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b₁).X r
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map J.linear (LinearMap.id : R →ₗ[k] R))

def nativeKellerMixedBarExteriorRightInherited21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 J.target b r) j 0 :=
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedRightInheritedInside21 F b I J r) (LinearMap.id : R →ₗ[k] R))

private theorem nativeKellerMixedBarExteriorRightInherited_ext21 {O C R V : Type*}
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

private theorem nativeKellerMixedBarExteriorRightInherited_rawExtra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightInherited21 F a b I J j r).comp
      (nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r) =
    (nativeKellerMixedBarExteriorRightRawExtra21 F a b J.target j r).comp
      (nativeKellerMixedBarExteriorCarryInside21 F a b I J j r) := by
  apply nativeKellerMixedBarExteriorRightInherited_ext21
  intro o x e
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let s' := nativeKellerMixedBarExteriorRightRawExtra21 F a b J.target j r
  let d := nativeKellerMixedBarExteriorCarryInside21 F a b I J j r
  let d' := nativeKellerMixedBarExteriorRightInherited21 F a b I J j r
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F J.target b r
  let t := o ⊗ₜ[k] (x ⊗ₜ[k] e)
  have h₀ : d t=o ⊗ₜ[k] (J.linear x ⊗ₜ[k] e) := by
    simp only [d,t,nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply]
  have h₁ : d' (o ⊗ₜ[k] ((E.symm (x ⊗ₜ[k] e)) ⊗ₜ[k] M.id b)) =
      o ⊗ₜ[k] ((E'.symm (J.linear x ⊗ₜ[k] e)) ⊗ₜ[k] M.id b) := by
    change nativeKellerMixedBarExteriorRightInherited21 F a b I J j r
      (o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b r).symm (x ⊗ₜ[k] e)) ⊗ₜ[k] M.id b)) =
      o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F J.target b r).symm (J.linear x ⊗ₜ[k] e)) ⊗ₜ[k] M.id b)
    simp only [nativeKellerMixedBarExteriorRightInherited21,TensorProduct.map_tmul,LinearMap.id_apply,
      nativeKellerMixedRightInheritedInside_split21]
  change d' (s t)=s' (d t)
  exact (congrArg d' (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j r o x e)).trans
    (h₁.trans ((nativeKellerMixedBarExteriorRightRawExtra_read21 F a b J.target j r o (J.linear x) e).symm.trans
      (congrArg s' h₀.symm)))

theorem nativeKellerMixedBarExteriorRightInherited_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightInherited21 F a b I J j r).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) =
    -((nativeKellerMixedBarExteriorRightExtra21 F a b J.target j r).comp
      (nativeKellerMixedBarExteriorCarryInside21 F a b I J j r)) := by
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let s' := nativeKellerMixedBarExteriorRightRawExtra21 F a b J.target j r
  let d := nativeKellerMixedBarExteriorCarryInside21 F a b I J j r
  let d' := nativeKellerMixedBarExteriorRightInherited21 F a b I J j r
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  let τ := j+nativeGraphKellerCellOutDegree21 J.target 0
  have h := nativeKellerMixedBarExteriorRightInherited_rawExtra21 F a b I J j r
  have hτ : τ=σ+1 := by
    have hJ := J.degree_match 0
    change j+nativeGraphKellerCellOutDegree21 J.target 0=j+nativeGraphKellerCellOutDegree21 I 0+1
    unfold nativeGraphKellerCellOutDegree21 at hJ ⊢
    omega
  change d'.comp (-(twist σ s)) = -((-(twist τ s')).comp d)
  rw [hτ,twist_succ,neg_neg]
  apply LinearMap.ext
  intro x
  have hx : d' (s x)=s' (d x) := LinearMap.congr_fun h x
  change d' ((-(twist σ s)) x) = -((twist σ s') (d x))
  by_cases hσ : σ%2=0
  · simp only [twist,if_pos hσ,LinearMap.neg_apply,map_neg]
    exact congrArg Neg.neg hx
  · simp only [twist,if_neg hσ,neg_neg,LinearMap.neg_apply]
    exact hx

#print axioms nativeKellerMixedRightInheritedInside21
#print axioms nativeKellerMixedRightInheritedInside_split21
#print axioms nativeKellerMixedBarExteriorCarryInside21
#print axioms nativeKellerMixedBarExteriorRightInherited21
#print axioms nativeKellerMixedBarExteriorRightInherited_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
