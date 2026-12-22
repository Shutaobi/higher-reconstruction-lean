import D5ActualSectionsEndLocalization
import D5ActualAtlasSectionsRestriction

/-! Exact ingress for the genuine finite affine faces: localization
of the original T-section restriction is equivalent to the tensor
comparison with its own readback on every original section. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u
variable {X : Scheme.{u}}

theorem nativeActualModuleLocalization_iff_tensorReadback
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules)
    (S : Submonoid (chartRing U))
    (ringLoc :
      letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (chartRing W)) :
    letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
    IsLocalizedModule S
      (show chartSections U T →ₗ[chartRing U] chartSections W T from nativeActualSectionsRestriction U W h T) ↔
    ∃ e : (chartRing W ⊗[chartRing U] chartSections U T) ≃ₗ[chartRing W] chartSections W T,
      ∀ x : chartSections U T,
        e ((1 : chartRing W) ⊗ₜ[chartRing U] x) = nativeActualSectionsRestriction U W h T x := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsLocalization S D := ringLoc
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R D (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
  change IsLocalizedModule S r ↔
    ∃ e : (D ⊗[R] chartSections U T) ≃ₗ[D] chartSections W T,
      ∀ x : chartSections U T, e ((1 : D) ⊗ₜ[R] x) = r x
  constructor
  · intro re
    letI : IsLocalizedModule S r := re
    exact ⟨nativeSectionTensorComparison (D:=D) S r, nativeSectionTensorComparison_one (D:=D) S r⟩
  · rintro ⟨e, read⟩
    let j : chartSections U T →ₗ[R] (D ⊗[R] chartSections U T) :=
      TensorProduct.mk R D (chartSections U T) 1
    letI : IsLocalizedModule S j := by
      change IsLocalizedModule S (TensorProduct.mk R D (chartSections U T) 1)
      infer_instance
    let E : (D ⊗[R] chartSections U T) ≃ₗ[R] chartSections W T := e.restrictScalars R
    have Eq : E.toLinearMap.comp j = r := LinearMap.ext read
    rw [← Eq]
    exact IsLocalizedModule.of_linearEquiv S j E

#print axioms nativeActualModuleLocalization_iff_tensorReadback
end HigherReconstruction.D5ActualAffine
end
