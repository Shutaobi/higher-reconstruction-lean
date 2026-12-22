import D5ActualModuleSelfExtensionSplitSectionEquiv
import D5ActualAtlasSectionsRestriction

/-! The actual section decomposition of a local self-extension
commutes with the same open restrictions in both directions.
The only section data are linear right inverses on the two opens
that already commute with these restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {U : X.Modules} (S : NativeActualModuleSelfExtension U)
variable {V W : X.Opens} (h : W ≤ V)
variable (sV : chartSections V U →ₗ[chartRing V] chartSections V S.middle)
variable (sW : chartSections W U →ₗ[chartRing W] chartSections W S.middle)
variable (qV : ∀ x, S.quotient.val.app (op V) (sV x) = x)
variable (qW : ∀ x, S.quotient.val.app (op W) (sW x) = x)
variable (iV : Function.Injective (fun x : chartSections V U => S.inclusion.val.app (op V) x))
variable (iW : Function.Injective (fun x : chartSections W U => S.inclusion.val.app (op W) x))
variable (natur : ∀ x : chartSections V U,
  nativeActualSectionsRestriction V W h S.middle (sV x) =
    sW (nativeActualSectionsRestriction V W h U x))

theorem sectionSplitEquiv_natural (z : chartSections V U × chartSections V U) :
    nativeActualSectionsRestriction V W h S.middle (sectionSplitEquiv S V sV qV iV z) =
      sectionSplitEquiv S W sW qW iW
        (nativeActualSectionsRestriction V W h U z.1, nativeActualSectionsRestriction V W h U z.2) := by
  let r : chartSections V S.middle →+ chartSections W S.middle :=
    (S.middle.val.presheaf.map (homOfLE h).op).hom
  simp only [sectionSplitEquiv_apply]
  change r (S.inclusion.val.app (op V) z.1 + sV z.2) =
    S.inclusion.val.app (op W) (nativeActualSectionsRestriction V W h U z.1) +
      sW (nativeActualSectionsRestriction V W h U z.2)
  rw [map_add]
  exact congrArg₂ (· + ·)
    (PresheafOfModules.naturality_apply S.inclusion.val (homOfLE h).op z.1).symm (natur z.2)

theorem sectionSplitEquiv_symm_natural (z : chartSections V S.middle) :
    let a := (sectionSplitEquiv S V sV qV iV).symm z
    (sectionSplitEquiv S W sW qW iW).symm (nativeActualSectionsRestriction V W h S.middle z) =
      (nativeActualSectionsRestriction V W h U a.1, nativeActualSectionsRestriction V W h U a.2) := by
  let e := sectionSplitEquiv S V sV qV iV
  let f := sectionSplitEquiv S W sW qW iW
  change f.symm (nativeActualSectionsRestriction V W h S.middle z) =
    (nativeActualSectionsRestriction V W h U (e.symm z).1,
      nativeActualSectionsRestriction V W h U (e.symm z).2)
  apply f.injective
  rw [f.apply_symm_apply]
  have t := sectionSplitEquiv_natural S h sV sW qV qW iV iW natur (e.symm z)
  change nativeActualSectionsRestriction V W h S.middle (e (e.symm z)) = _ at t
  rw [e.apply_symm_apply] at t
  exact t

#print axioms sectionSplitEquiv_natural
#print axioms sectionSplitEquiv_symm_natural
end HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
end
