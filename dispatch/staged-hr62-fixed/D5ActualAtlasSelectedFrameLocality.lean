import D5ActualAtlasSelectedFrameTensor
import D5ActualAtlasSectionLocalizationTensorReadback
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-! A given finite frame of the original T itself has the necessary
finite-projective module, and its genuine frame read supplies the
localization of the literal original T-section restriction. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v
variable {X : Scheme.{u}} {I : Type v} [Fintype I] [DecidableEq I]
variable {T : X.Modules} {U W : X.Opens}

theorem nativeActualFreeFrame_finite_projective (F : NativeActualFreeFrame I T U) :
    Module.Finite (chartRing U) (chartSections U T) ∧
      Module.Projective (chartRing U) (chartSections U T) := by
  let b := Basis.ofEquivFun F
  letI : Module.Free (chartRing U) (chartSections U T) := Module.Free.of_basis b
  exact ⟨Module.Finite.of_basis b, inferInstance⟩

theorem nativeActualFreeFrameFaceReads_localizes
    (h : W ≤ U) (F : NativeActualFreeFrame I T U) (G : NativeActualFreeFrame I T W)
    (reads : NativeActualFreeFrameFaceReads h F G) (S : Submonoid (chartRing U))
    (ringLoc :
      letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (chartRing W)) :
    letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
    IsLocalizedModule S
      (show chartSections U T →ₗ[chartRing U] chartSections W T from
        nativeActualSectionsRestriction U W h T) := by
  letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
  exact (nativeActualModuleLocalization_iff_tensorReadback U W h T S ringLoc).mpr
    ⟨nativeActualFreeFrameTensor h F G, nativeActualFreeFrameTensor_reads_original h F G reads⟩

#print axioms nativeActualFreeFrame_finite_projective
#print axioms nativeActualFreeFrameFaceReads_localizes
end HigherReconstruction.D5ActualAffine
end
