import D5ActualAtlasSectionsRestriction
import D5NativeKMPrincipalScalarsLocalization
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! The genuine structure-sheaf module, not an imposed chart module:
on the exact first KM charts and their overlap its actual restriction
localizes along the denominator from the original completed base.
This does not identify any nontrivial tilting summand. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

def nativeStructureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

theorem nativeStructureModule_chart_finite_projective (X : Scheme.{u}) (W : X.Opens) :
    Module.Finite (chartRing W) (chartSections W (nativeStructureModule X)) ∧
      Module.Projective (chartRing W) (chartSections W (nativeStructureModule X)) := by
  change Module.Finite (chartRing W) (chartRing W) ∧ Module.Projective (chartRing W) (chartRing W)
  exact ⟨inferInstance,inferInstance⟩

theorem actualStructureModule_restriction_localized {X : Scheme.{u}}
    (U W : X.Opens) (h : W ≤ U) (S : Submonoid (X.presheaf.obj (op U))) :
    letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) :=
      (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∀ [IsLocalization S (X.presheaf.obj (op W))],
      IsLocalizedModule S (nativeActualSectionsRestriction U W h (nativeStructureModule X)) := by
  let A : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra A D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  intro hloc
  change IsLocalizedModule S (Algebra.linearMap A D)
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

end HigherReconstruction.D5ActualAffine

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K]

theorem kmChart_nativeStructureSections_basePrincipal_localized
    (c : K) (d : Side (Local.BaseRing c)) (s : Local.BaseRing c) :
    IsLocalizedModule (Submonoid.powers ((chartNativeScalar c d) s))
      (nativeActualSectionsRestriction ⊤ (PrimeSpectrum.basicOpen ((chartCoeff c d) s)) le_top
        (nativeStructureModule (Spec (chartRing c d)))) := by
  letI := nativeSpecBasicScalar (chartRing c d) ((chartCoeff c d) s)
  haveI : IsLocalization.Away ((chartNativeScalar c d) s)
      (nativeSpecBasicSections (chartRing c d) ((chartCoeff c d) s)) :=
    kmChart_nativeBasePrincipal_localizes c d s
  exact actualStructureModule_restriction_localized ⊤ _ le_top _

theorem kmOverlap_nativeStructureSections_basePrincipal_localized
    (c : K) (d : Side (Local.BaseRing c)) (s : Local.BaseRing c) :
    IsLocalizedModule (Submonoid.powers ((overlapNativeScalar c d) s))
      (nativeActualSectionsRestriction ⊤ (PrimeSpectrum.basicOpen ((overlapCoeff c d) s)) le_top
        (nativeStructureModule (Spec (overlapRing c d)))) := by
  letI := nativeSpecBasicScalar (overlapRing c d) ((overlapCoeff c d) s)
  haveI : IsLocalization.Away ((overlapNativeScalar c d) s)
      (nativeSpecBasicSections (overlapRing c d) ((overlapCoeff c d) s)) :=
    kmOverlap_nativeBasePrincipal_localizes c d s
  exact actualStructureModule_restriction_localized ⊤ _ le_top _

#print axioms HigherReconstruction.D5ActualAffine.nativeStructureModule_chart_finite_projective
#print axioms HigherReconstruction.D5ActualAffine.actualStructureModule_restriction_localized
#print axioms kmChart_nativeStructureSections_basePrincipal_localized
#print axioms kmOverlap_nativeStructureSections_basePrincipal_localized

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
