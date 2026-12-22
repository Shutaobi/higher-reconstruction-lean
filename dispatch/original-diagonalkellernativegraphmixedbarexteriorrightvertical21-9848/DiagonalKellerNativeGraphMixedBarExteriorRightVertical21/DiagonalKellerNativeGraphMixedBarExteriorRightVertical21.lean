import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightExtra21

/-! The two original right end vertical terms, in explicit LastBSplit
coordinates. The old exterior differential has phase twist(j+|inside|);
the new suspended final differential has the negative of that phase.
The replacement exterior is the original closed identity. The separate
side-site comparison identifies the split map with the roster entry. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightRawOutsideD21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I j (r+1) :=
  let O := (L.hom a₁ a).X j
  let C := NativeGraphKellerCellInput21 F I
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (LinearMap.id : C →ₗ[k] C) ((M.hom b b₁).d r))

theorem nativeKellerMixedBarExteriorRightRawOutsideD_pure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : NativeGraphKellerCellInput21 F I) (e : (M.hom b b₁).X r) :
    nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I j r (o ⊗ₜ[k] (x ⊗ₜ[k] e)) =
      o ⊗ₜ[k] (x ⊗ₜ[k] ((M.hom b b₁).d r e)) := by
  simp only [nativeKellerMixedBarExteriorRightRawOutsideD21,TensorProduct.map_tmul,LinearMap.id_apply]

def nativeKellerMixedBarExteriorRightOutsideD21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I j (r+1) :=
  twist (j+nativeGraphKellerCellOutDegree21 I 0)
    (nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I j r)

def nativeKellerMixedRightRawInsertedDInside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (r : ℤ) :
    NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b (r+1)) :=
  let C := NativeGraphKellerCellInput21 F I
  (nativeKellerMixedLastBSplit21 F I b (r+1)).symm.toLinearMap.comp
    ((TensorProduct.map (LinearMap.id : C →ₗ[k] C) ((M.hom b b₁).d r)).comp
      (nativeKellerMixedLastBSplit21 F I b r).toLinearMap)

theorem nativeKellerMixedRightRawInsertedDInside_split21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (r : ℤ)
    (x : NativeGraphKellerCellInput21 F I) (e : (M.hom b b₁).X r) :
    nativeKellerMixedRightRawInsertedDInside21 F b I r
        ((nativeKellerMixedLastBSplit21 F I b r).symm (x ⊗ₜ[k] e)) =
      (nativeKellerMixedLastBSplit21 F I b (r+1)).symm (x ⊗ₜ[k] ((M.hom b b₁).d r e)) := by
  let C := NativeGraphKellerCellInput21 F I
  let E := nativeKellerMixedLastBSplit21 F I b r
  let E' := nativeKellerMixedLastBSplit21 F I b (r+1)
  let d := (M.hom b b₁).d r
  change E'.symm ((TensorProduct.map (LinearMap.id : C →ₗ[k] C) d) (E (E.symm (x ⊗ₜ[k] e)))) =
    E'.symm (x ⊗ₜ[k] d e)
  rw [LinearEquiv.apply_symm_apply,TensorProduct.map_tmul,LinearMap.id_apply]

def nativeKellerMixedBarExteriorRightRawInsertedD21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b (r+1)) j 0 :=
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedRightRawInsertedDInside21 F b I r) (LinearMap.id : R →ₗ[k] R))

theorem nativeKellerMixedBarExteriorRightRawInsertedD_split21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : NativeGraphKellerCellInput21 F I) (e : (M.hom b b₁).X r)
    (v : (M.hom b b).X 0) :
    nativeKellerMixedBarExteriorRightRawInsertedD21 F a b I j r
        (o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b r).symm (x ⊗ₜ[k] e)) ⊗ₜ[k] v)) =
      o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b (r+1)).symm
        (x ⊗ₜ[k] ((M.hom b b₁).d r e))) ⊗ₜ[k] v) := by
  simp only [nativeKellerMixedBarExteriorRightRawInsertedD21,TensorProduct.map_tmul,LinearMap.id_apply,
    nativeKellerMixedRightRawInsertedDInside_split21]

def nativeKellerMixedBarExteriorRightInsertedD21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b (r+1)) j 0 :=
  -(twist (j+nativeGraphKellerCellOutDegree21 I 0)
    (nativeKellerMixedBarExteriorRightRawInsertedD21 F a b I j r))

private theorem nativeKellerMixedBarExteriorRightVertical_ext21 {O C R V : Type*}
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

private theorem nativeKellerMixedBarExteriorRightRawInsertedD_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightRawInsertedD21 F a b I j r).comp
        (nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r) =
      (nativeKellerMixedBarExteriorRightRawExtra21 F a b I j (r+1)).comp
        (nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I j r) := by
  apply nativeKellerMixedBarExteriorRightVertical_ext21
  intro o x e
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let s' := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j (r+1)
  let d := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I j r
  let d' := nativeKellerMixedBarExteriorRightRawInsertedD21 F a b I j r
  let t := o ⊗ₜ[k] (x ⊗ₜ[k] e)
  let de := (M.hom b b₁).d r e
  change d' (s t)=s' (d t)
  calc
    _ = d' (o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b r).symm (x ⊗ₜ[k] e)) ⊗ₜ[k] M.id b)) :=
      congrArg d' (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j r o x e)
    _ = o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b (r+1)).symm (x ⊗ₜ[k] de)) ⊗ₜ[k] M.id b) :=
      nativeKellerMixedBarExteriorRightRawInsertedD_split21 F a b I j r o x e (M.id b)
    _ = s' (o ⊗ₜ[k] (x ⊗ₜ[k] de)) :=
      (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j (r+1) o x de).symm
    _ = _ := congrArg s' (nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b I j r o x e).symm

theorem nativeKellerMixedBarExteriorRightInsertedD_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightInsertedD21 F a b I j r).comp
        (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) =
      -((nativeKellerMixedBarExteriorRightExtra21 F a b I j (r+1)).comp
        (nativeKellerMixedBarExteriorRightOutsideD21 F a b I j r)) := by
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let s' := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j (r+1)
  let d := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I j r
  let d' := nativeKellerMixedBarExteriorRightRawInsertedD21 F a b I j r
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  have h : d'.comp s=s'.comp d := nativeKellerMixedBarExteriorRightRawInsertedD_extra21 F a b I j r
  apply LinearMap.ext
  intro x
  change (-(twist σ d')) ((-(twist σ s)) x) = -((-(twist σ s')) ((twist σ d) x))
  by_cases e : σ%2=0
  · simp only [twist,if_pos e,LinearMap.neg_apply,map_neg,neg_neg]
    exact LinearMap.congr_fun h x
  · simp only [twist,if_neg e,neg_neg,LinearMap.neg_apply,map_neg]
    exact LinearMap.congr_fun h x

private theorem nativeKellerMixedBarExteriorRightRawNewOutsideD_extra_zero21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightRawOutsideD21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0).comp
      (nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r) = 0 := by
  apply nativeKellerMixedBarExteriorRightVertical_ext21
  intro o x e
  let J := nativeKellerMixedAppendLastB21 I b r
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let d := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b J j 0
  let y := (nativeKellerMixedLastBSplit21 F I b r).symm (x ⊗ₜ[k] e)
  change d (s (o ⊗ₜ[k] (x ⊗ₜ[k] e)))=0
  exact (congrArg d (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j r o x e)).trans
    ((nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b J j 0 o y (M.id b)).trans
      (by simp only [M.closed,TensorProduct.tmul_zero]))

theorem nativeKellerMixedBarExteriorRightNewOutsideD_extra_zero21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightOutsideD21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) = 0 := by
  let J := nativeKellerMixedAppendLastB21 I b r
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let d := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b J j 0
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  let τ := j+nativeGraphKellerCellOutDegree21 J 0
  have h : d.comp s=0 := nativeKellerMixedBarExteriorRightRawNewOutsideD_extra_zero21 F a b I j r
  apply LinearMap.ext
  intro x
  have hx : d (s x)=0 := LinearMap.congr_fun h x
  change (twist τ d) ((-(twist σ s)) x)=0
  by_cases ht : τ%2=0 <;> by_cases hs : σ%2=0 <;> simp [twist, *]
  all_goals
    first
    | exact hx
    | exact (LinearMap.neg_apply d (s x)).trans ((congrArg Neg.neg hx).trans (neg_zero _))

#print axioms nativeKellerMixedBarExteriorRightOutsideD21
#print axioms nativeKellerMixedRightRawInsertedDInside_split21
#print axioms nativeKellerMixedBarExteriorRightRawInsertedD_split21
#print axioms nativeKellerMixedBarExteriorRightInsertedD21
#print axioms nativeKellerMixedBarExteriorRightInsertedD_extra21
#print axioms nativeKellerMixedBarExteriorRightNewOutsideD_extra_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
