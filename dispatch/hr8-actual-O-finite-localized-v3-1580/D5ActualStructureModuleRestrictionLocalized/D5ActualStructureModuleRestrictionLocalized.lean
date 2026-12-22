import D5ActualStructureModuleFiniteProjective
import D5ActualAtlasSectionsRestriction
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! Localize the actual O-module using the actual structure-sheaf map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

theorem actualStructureModule_restriction_localized {X : Scheme.{u}}
    (U W : X.Opens) (h : W ≤ U) (S : Submonoid (X.presheaf.obj (op U))) :
    letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) :=
      (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    letI : Module (chartRing U) (chartSections W (nativeStructureModule X)) :=
      nativeActualSectionModule U W h (nativeStructureModule X)
    ∀ [IsLocalization S (X.presheaf.obj (op W))],
      IsLocalizedModule S (nativeActualSectionsRestriction U W h (nativeStructureModule X)) := by
  let A : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra A D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  change ∀ [IsLocalization S D], IsLocalizedModule S (Algebra.linearMap A D)
  intro hloc
  constructor
  · intro s
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun z : D => algebraMap A D (s:A) • z)
    exact (IsLocalization.map_units D s).smul_bijective
  · intro y
    obtain ⟨⟨x,t⟩,hy⟩ := IsLocalization.surj S y
    refine ⟨⟨x,t⟩, ?_⟩
    change algebraMap A D (t:A) * y = algebraMap A D x
    exact (mul_comm _ _).trans hy
  · intro x y hxy
    change algebraMap A D x = algebraMap A D y at hxy
    exact (IsLocalization.eq_iff_exists S D).mp hxy

#print axioms actualStructureModule_restriction_localized

end HigherReconstruction.D5ActualAffine
end
