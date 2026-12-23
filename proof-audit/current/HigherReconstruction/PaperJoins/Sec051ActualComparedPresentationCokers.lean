import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearMap

/-! Change between the *two actual presentations* of Z/I in the Ext¹
calculation. This part only uses ordinary modules, not the derived category. -/
set_option autoImplicit false
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.ExtStage.Compare
universe u
variable {Z X Y : Type u} [CommRing Z] [AddCommGroup X] [Module Z X]
    [AddCommGroup Y] [Module Z Y] (N : Type u) [AddCommGroup N] [Module Z N]

abbrev extensions51 (K : Submodule Z X) :=
  LinearMap.range (LinearMap.lcomp Z N K.subtype)

def subArrow51 (K : Submodule Z X) (J : Submodule Z Y) (f : X →ₗ[Z] Y)
    (hf : ∀ x : K, f x ∈ J) : K →ₗ[Z] J :=
  (f.comp K.subtype).codRestrict J hf

def pull51 (K : Submodule Z X) (J : Submodule Z Y) (f : X →ₗ[Z] Y)
    (hf : ∀ x : K, f x ∈ J) :
    ((J →ₗ[Z] N) ⧸ extensions51 N J) →ₗ[Z] ((K →ₗ[Z] N) ⧸ extensions51 N K) :=
  (extensions51 N J).liftQ
    ((extensions51 N K).mkQ.comp (LinearMap.lcomp Z N (subArrow51 K J f hf))) (by
      rintro _ ⟨w, rfl⟩
      apply (Submodule.Quotient.mk_eq_zero (extensions51 N K)).mpr
      exact ⟨w.comp f, LinearMap.ext (fun _ => rfl)⟩)

theorem pull_comp51 (K : Submodule Z X) (J : Submodule Z Y) (f : X →ₗ[Z] Y) (g : Y →ₗ[Z] X)
    (hf : ∀ x : K, f x ∈ J) (hg : ∀ y : J, g y ∈ K)
    (homotopy : ∀ x : X, g (f x) - x ∈ K) (c : (K →ₗ[Z] N) ⧸ extensions51 N K) :
    pull51 N K J f hf (pull51 N J K g hg c) = c := by
  obtain ⟨u, rfl⟩ := (extensions51 N K).mkQ_surjective c
  let h : X →ₗ[Z] K := ((g.comp f) - LinearMap.id).codRestrict K homotopy
  change (extensions51 N K).mkQ ((u.comp (subArrow51 J K g hg)).comp (subArrow51 K J f hf)) =
    (extensions51 N K).mkQ u
  apply (Submodule.Quotient.eq (extensions51 N K)).mpr
  refine ⟨u.comp h, LinearMap.ext (fun x => ?_)⟩
  let v := subArrow51 J K g hg (subArrow51 K J f hf x)
  change u (h x.val) = u v - u x
  exact (congrArg u (show h x.val = v - x from Subtype.ext rfl)).trans (u.map_sub v x)

def presentationCokersEquiv51 (K : Submodule Z X) (J : Submodule Z Y)
    (f : X →ₗ[Z] Y) (g : Y →ₗ[Z] X) (hf : ∀ x : K, f x ∈ J) (hg : ∀ y : J, g y ∈ K)
    (hfg : ∀ x : X, g (f x) - x ∈ K) (hgf : ∀ y : Y, f (g y) - y ∈ J) :
    ((J →ₗ[Z] N) ⧸ extensions51 N J) ≃ₗ[Z] ((K →ₗ[Z] N) ⧸ extensions51 N K) :=
  LinearEquiv.ofLinear (pull51 N K J f hf) (pull51 N J K g hg)
    (LinearMap.ext (pull_comp51 N K J f g hf hg hfg))
    (LinearMap.ext (pull_comp51 N J K g f hg hf hgf))

theorem presentationCokersEquiv_mk51 (K : Submodule Z X) (J : Submodule Z Y)
    (f : X →ₗ[Z] Y) (g : Y →ₗ[Z] X) (hf : ∀ x : K, f x ∈ J) (hg : ∀ y : J, g y ∈ K)
    (hfg : ∀ x : X, g (f x) - x ∈ K) (hgf : ∀ y : Y, f (g y) - y ∈ J) (v : J →ₗ[Z] N) :
    presentationCokersEquiv51 N K J f g hf hg hfg hgf ((extensions51 N J).mkQ v) =
      (extensions51 N K).mkQ (v.comp (subArrow51 K J f hf)) := rfl

#print axioms presentationCokersEquiv51
#print axioms presentationCokersEquiv_mk51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.ExtStage.Compare
