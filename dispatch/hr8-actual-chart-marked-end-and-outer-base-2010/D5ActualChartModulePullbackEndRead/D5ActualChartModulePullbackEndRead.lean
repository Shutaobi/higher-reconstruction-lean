import D5ActualChartEndLocalization
import D5ActualAtlasSectionsRestriction

/-! This is the affine pullback comparison on actual section modules.
The base map is the given scheme morphism's literal app(U). The
comparison must read the given section map of the same bundle; the
statement neither constructs a substitute pullback nor assumes
localization of an arbitrary scalar change. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u

abbrev nativeActualPullbackRing {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) :=
  Y.presheaf.obj (op (g ⁻¹ᵁ U))

structure NativeActualChartModulePullback
    {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens)
    (T : X.Modules) (T' : Y.Modules) where
  sections :
    let R := X.presheaf.obj (op U)
    letI : Module R (chartSections (g ⁻¹ᵁ U) T') :=
      Module.compHom (chartSections (g ⁻¹ᵁ U) T') (g.app U).hom
    chartSections U T →ₗ[R] chartSections (g ⁻¹ᵁ U) T'
  comparison :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    (D ⊗[R] chartSections U T) ≃ₗ[D] chartSections (g ⁻¹ᵁ U) T'
  reads :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    ∀ z : chartSections U T, comparison ((1 : D) ⊗ₜ[R] z) = sections z

namespace NativeActualChartModulePullback
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}
variable (P : NativeActualChartModulePullback g U T T')

theorem actualEndComparison_reads_same_section
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (f : Module.End (X.presheaf.obj (op U)) (chartSections U T))
    (z : chartSections U T) :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    letI : Module.Finite R (chartSections U T) := fin
    letI : Module.Projective R (chartSections U T) := proj
    letI : Module R (Module.End D (chartSections (g ⁻¹ᵁ U) T')) :=
      Module.compHom (Module.End D (chartSections (g ⁻¹ᵁ U) T')) (g.app U).hom
    letI : IsScalarTower R D (Module.End D (chartSections (g ⁻¹ᵁ U) T')) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    nativeEndRestriction P.comparison f (P.sections z) = P.sections (f z) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Module.Finite R (chartSections U T) := fin
  letI : Module.Projective R (chartSections U T) := proj
  letI : Module R (Module.End D (chartSections (g ⁻¹ᵁ U) T')) :=
    Module.compHom (Module.End D (chartSections (g ⁻¹ᵁ U) T')) (g.app U).hom
  letI : IsScalarTower R D (Module.End D (chartSections (g ⁻¹ᵁ U) T')) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have read := nativeEndRestriction_apply P.comparison f z
  rw [P.reads z, P.reads (f z)] at read
  exact read

#print axioms actualEndComparison_reads_same_section
end NativeActualChartModulePullback
end HigherReconstruction.D5ActualAffine
end
