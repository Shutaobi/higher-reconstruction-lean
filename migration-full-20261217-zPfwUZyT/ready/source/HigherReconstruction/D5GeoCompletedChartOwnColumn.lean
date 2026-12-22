import HigherReconstruction.D5GeoCompletedChartColumnAction
import Mathlib.LinearAlgebra.Prod

/-!
Do not trade the original column for an isomorphic module silently.
Restrict the augmentation to (1-p)Γp, and prove conjugacy of the full
left actions for every coefficient, including the actual labelled
arrows and the extending projector.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
universe u
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
variable {R Γ A : Type u} [CommRing R] [Ring Γ] [Ring A] [Algebra R Γ] [Algebra R A]
  (f : Γ →ₐ[R] A) (p : Γ)

theorem restrict_column (x : ↥(rest R p)) : f x.val ∈ rest R (f p) :=
  ⟨(map_mul f _ _).symm.trans (congrArg f x.property.1),
    (map_mul f _ _).symm.trans ((congrArg f x.property.2).trans (map_zero f))⟩

def restriction : ↥(rest R p) →ₗ[R] ↥(rest R (f p)) :=
  (f.toLinearMap.comp (rest R p).subtype).codRestrict _ (restrict_column f p)

variable (hf : Function.Bijective f)
include hf in
theorem restriction_bijective : Function.Bijective (restriction f p) := by
  refine ⟨fun x y h => Subtype.ext (hf.injective (congrArg Subtype.val h)),?_⟩
  intro y
  obtain ⟨x,hx⟩ := hf.surjective y.val
  have h : x ∈ rest R p := by
    constructor
    · apply hf.injective
      rw [map_mul,hx]
      exact y.property.1
    · apply hf.injective
      rw [map_mul,hx,map_zero]
      exact y.property.2
  exact ⟨⟨x,h⟩,Subtype.ext hx⟩

def restrictGenerator : (R × ↥(rest R p)) ≃ₗ[R] R × ↥(rest R (f p)) :=
  (LinearEquiv.refl R R).prodCongr (LinearEquiv.ofBijective _ (restriction_bijective f p hf))

local notation "L₀" => restrictGenerator f p hf
theorem on_free (x : R) : L₀ (x,0) = (x,0) :=
  Prod.ext rfl (map_zero (LinearEquiv.ofBijective _ (restriction_bijective f p hf)))

theorem on_put (x : R × ↥(rest R p)) :
    put R (f p) (L₀ x) = f (put R p x) := by
  change x.1 • f p + f x.2.val = f (x.1 • p + x.2.val)
  rw [map_add,map_smul]

variable (h : Scalar R (f p))

include hf h in
theorem original_scalar : Scalar R p where
  idem := hf.injective ((map_mul f _ _).trans h.idem)
  corner x := by
    obtain ⟨r,hr,uniq⟩ := h.corner (f x)
    refine ⟨r,hf.injective ?_,fun t ht => uniq t ?_⟩
    · rw [map_mul,map_mul,map_smul]
      exact hr
    · rw [←map_mul,←map_mul,ht,map_smul]

local notation "h₀" => original_scalar f p hf h
theorem conjugated (a : Γ) :
    (L₀).conj ((h₀).push a) = h.push (f a) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (L₀).surjective y
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  apply h.put_injective
  change put R (f p) (L₀ ((h₀).act a x)) = put R (f p) (h.act (f a) (L₀ x))
  rw [on_put,(h₀).put_act,h.put_act,on_put,map_mul]

theorem original_bijective (bij : Function.Bijective (h.push.comp f)) :
    Function.Bijective (h₀).push := by
  change Function.Bijective (fun a => (h₀).push a)
  have eq : (fun a => (h₀).push a) = (L₀).conj.symm ∘ (h.push.comp f) := by
    funext a
    exact ((L₀).conj.symm_apply_eq.mpr (conjugated f p hf h a).symm).symm
  rw [eq]
  exact (L₀).conj.symm.bijective.comp bij

#print axioms restriction_bijective
#print axioms on_free
#print axioms on_put
#print axioms original_scalar
#print axioms conjugated
#print axioms original_bijective
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
