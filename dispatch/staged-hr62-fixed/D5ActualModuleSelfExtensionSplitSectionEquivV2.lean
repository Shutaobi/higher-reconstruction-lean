import D5ActualModuleSelfExtensionKernelSections
import Mathlib.LinearAlgebra.Prod

/-! On one actual open the given sectionwise right inverse of
the literal quotient makes the middle sections the direct product
of the two endpoint section modules. No global splitting follows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {U : X.Modules} (S : NativeActualModuleSelfExtension U)
variable (V : X.Opens)
variable (s : chartSections V U →ₗ[chartRing V] chartSections V S.middle)

def sectionSplitForward :
    (chartSections V U × chartSections V U) →ₗ[chartRing V] chartSections V S.middle :=
  ((S.inclusion.val.app (op V)).hom).coprod s

theorem sectionSplitForward_apply (z : chartSections V U × chartSections V U) :
    sectionSplitForward S V s z = (S.inclusion.val.app (op V) z.1 : chartSections V S.middle) + s z.2 :=
  rfl

theorem sectionSplitForward_quotient
    (hs : ∀ x, S.quotient.val.app (op V) (s x) = x)
    (z : chartSections V U × chartSections V U) :
    S.quotient.val.app (op V) (sectionSplitForward S V s z) = z.2 := by
  let q : chartSections V S.middle →ₗ[chartRing V] chartSections V U :=
    (S.quotient.val.app (op V)).hom
  have zero : q (S.inclusion.val.app (op V) z.1) = 0 :=
    congrArg (fun f : U ⟶ U => f.val.app (op V) z.1) S.comp_zero
  change q ((S.inclusion.val.app (op V) z.1 : chartSections V S.middle) + s z.2) = z.2
  rw [map_add, zero, zero_add]
  exact hs z.2

theorem sectionSplitForward_bijective
    (hs : ∀ x, S.quotient.val.app (op V) (s x) = x)
    (hi : Function.Injective (fun x : chartSections V U => S.inclusion.val.app (op V) x)) :
    Function.Bijective (sectionSplitForward S V s) := by
  constructor
  · intro z w h
    have h₂ : z.2 = w.2 := (sectionSplitForward_quotient S V s hs z).symm.trans
      ((congrArg (fun y : chartSections V S.middle => S.quotient.val.app (op V) y) h).trans
        (sectionSplitForward_quotient S V s hs w))
    refine Prod.ext (hi ?_) h₂
    change (S.inclusion.val.app (op V) z.1 : chartSections V S.middle) + s z.2 =
      (S.inclusion.val.app (op V) w.1 : chartSections V S.middle) + s w.2 at h
    rw [h₂] at h
    exact add_right_cancel h
  · intro z
    let q : chartSections V S.middle →ₗ[chartRing V] chartSections V U :=
      (S.quotient.val.app (op V)).hom
    let y := q z
    let r := z - s y
    have zero : S.quotient.val.app (op V) r = 0 := by
      change q (z - s y) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (hs y).symm
    obtain ⟨x, hx⟩ := (section_kernel_iff S (op V) r).mp zero
    refine ⟨(x, y), ?_⟩
    change (S.inclusion.val.app (op V) x : chartSections V S.middle) + s y = z
    exact (congrArg (fun m : chartSections V S.middle => m + s y) hx).trans (sub_add_cancel z (s y))

def sectionSplitEquiv
    (hs : ∀ x, S.quotient.val.app (op V) (s x) = x)
    (hi : Function.Injective (fun x : chartSections V U => S.inclusion.val.app (op V) x)) :
    (chartSections V U × chartSections V U) ≃ₗ[chartRing V] chartSections V S.middle :=
  LinearEquiv.ofBijective (sectionSplitForward S V s) (sectionSplitForward_bijective S V s hs hi)

theorem sectionSplitEquiv_apply
    (hs : ∀ x, S.quotient.val.app (op V) (s x) = x)
    (hi : Function.Injective (fun x : chartSections V U => S.inclusion.val.app (op V) x))
    (z : chartSections V U × chartSections V U) :
    sectionSplitEquiv S V s hs hi z = (S.inclusion.val.app (op V) z.1 : chartSections V S.middle) + s z.2 :=
  rfl

#print axioms sectionSplitForward_quotient
#print axioms sectionSplitEquiv_apply
end HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
end
