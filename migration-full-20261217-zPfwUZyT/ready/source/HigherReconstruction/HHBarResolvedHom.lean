import HigherReconstruction.HHBarKResolution

/-!
# §4: cochains and the Ext realization for *any* K-projective resolution

A homogeneous degree-p right-Q map out of D, with values in T in degree
zero, vanishes off degree −p. Its differential is −(−1)^p times
precomposition. This model is not tied to a choice of bar resolution.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable (D : Resolution P U) (W : RightAct k R T)

def resolvedCochains (p : ℤ) : Submodule k (D.X →ₗ[k] T) where
  carrier := {F | (∀ z q, F (D.dg.action.act q z) = W.act (P.π q) (F z)) ∧
    ∀ n : ℤ, n ≠ -p → ∀ z ∈ D.dg.weight n, F z = 0}
  zero_mem' := by
    constructor
    · intro z q; simp
    · intro _ _ _ _; rfl
  add_mem' := by
    intro F G hF hG
    constructor
    · intro z q
      simp only [LinearMap.add_apply,hF.1 z q,hG.1 z q,map_add]
    · intro n hn z hz
      simp only [LinearMap.add_apply,hF.2 n hn z hz,hG.2 n hn z hz,add_zero]
  smul_mem' := by
    intro a F hF
    constructor
    · intro z q
      simp only [LinearMap.smul_apply,hF.1 z q,map_smul]
    · intro n hn z hz
      simp only [LinearMap.smul_apply,hF.2 n hn z hz,smul_zero]

theorem resolved_precomp {p : ℤ} (F : resolvedCochains D W p) :
    F.val.comp D.dg.δ ∈ resolvedCochains D W (p+1) := by
  constructor
  · intro x q
    have e : (F.val.comp D.dg.δ).comp (D.dg.action.act q) =
        (W.act (P.π q)).comp (F.val.comp D.dg.δ) := by
      apply D.ext_grade
      intro i z hz
      simp only [LinearMap.comp_apply,D.dg.leibniz i z hz,map_add,map_smul,
        F.property.1,P.π_dQ,map_zero,LinearMap.zero_apply,smul_zero,add_zero]
    exact LinearMap.congr_fun e x
  · intro i hi x hx
    exact F.property.2 (i+1) (by omega) _ (D.dg.δ_grade _ _ hx)

noncomputable def resolvedD (p : ℤ) : resolvedCochains D W p →ₗ[k] resolvedCochains D W (p+1) where
  toFun F := koszulSign k (p+1) • (⟨F.val.comp D.dg.δ,resolved_precomp D W F⟩ :
    resolvedCochains D W (p+1))
  map_add' F G := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact smul_add _ (F.val (D.dg.δ x)) (G.val (D.dg.δ x))
  map_smul' c F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact smul_comm (koszulSign k (p+1)) c (F.val (D.dg.δ x))

theorem resolvedD_value (p : ℤ) (F : resolvedCochains D W p) (x : D.X) :
    (resolvedD D W p F).val x = koszulSign k (p+1) • F.val (D.dg.δ x) := rfl

theorem resolvedD_sq (p : ℤ) (F : resolvedCochains D W p) :
    resolvedD D W (p+1) (resolvedD D W p F) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [resolvedD_value,resolvedD_value,D.dg.square,map_zero,smul_zero,smul_zero]
  rfl

noncomputable def resolvedSystem : HHArityCone.System where
  V p := ↥(resolvedCochains D W p)
  d p := (resolvedD D W p).toAddMonoidHom
  sq p F := resolvedD_sq D W p F

/-- H p has degree p+1. The conventional Ext argument is r. -/
abbrev resolvedExt (r : ℤ) := (resolvedSystem D W).H (r-1)

variable (P U) in
noncomputable def normalResolvedChain :
    (normalSystem P U W).Hom (resolvedSystem (normalResolution P U) W) where
  app p := AddMonoidHom.id _
  comm p F := by
    apply Subtype.ext
    exact normalHomD_formula P U W p F

variable (P U) in
noncomputable def normalResolvedH (p : ℤ) :
    (normalSystem P U W).H p ≃+ (resolvedSystem (normalResolution P U) W).H p :=
  AddEquiv.ofBijective ((normalResolvedChain P U W).onH p)
    (componentwise_bijective (normalResolvedChain P U W) (fun _ => Function.bijective_id) p)

#print axioms resolvedD_sq
#print axioms normalResolvedH
end HigherReconstruction.HHBarMap

