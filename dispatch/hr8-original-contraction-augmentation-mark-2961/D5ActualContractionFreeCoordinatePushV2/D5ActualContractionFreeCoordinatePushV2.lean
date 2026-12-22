import D5ActualContractionGlobalFreeSplit
import D5ActualFreeSectionEndCoordinates
import D5ActualOriginalGlobalSectionColumn

/-! The free-column coordinate map for the actual old split unit.
The new coordinate module is R times the kernel of the genuine
global original projection; the End action is the same evaluation
on the actual global section module, written in those coordinates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
variable (split : j ≫ p = 𝟙 _)

def nativeActualContractionFreeCoordinatePush :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    End T →ₐ[R] Module.End R (R × LinearMap.ker F.proj) := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  exact F.endCoordinates.toAlgHom.comp (nativeActualGlobalEndPush a T)

def nativeActualContractionFreeCoordinateColumn :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    (R × LinearMap.ker F.proj) →ₗ[R] End T := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  exact (nativeActualOriginalGlobalSectionColumn a p).comp F.coordinates.symm.toLinearMap

theorem nativeActualContractionFreeCoordinateColumn_reads :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    ∀ x : R × LinearMap.ker F.proj,
      nativeActualContractionFreeCoordinatePush π topIso j p split
        (nativeActualContractionFreeCoordinateColumn π topIso j p split x) (1,0) = x := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  change ∀ x : R × LinearMap.ker F.proj,
    nativeActualContractionFreeCoordinatePush π topIso j p split
      (nativeActualContractionFreeCoordinateColumn π topIso j p split x) (1,0) = x
  intro x
  change F.endCoordinates (nativeActualGlobalEndPush a T
    (nativeActualOriginalGlobalSectionColumn a p (F.coordinates.symm x))) (1,0) = x
  rw [F.endCoordinates_free_unit]
  have exactFreeUnit := nativeActualContractionGlobalFreeSplit_reads_unit π topIso j p split
  change F.coordinates (nativeActualGlobalEndPush a T
    (nativeActualOriginalGlobalSectionColumn a p (F.coordinates.symm x)) (F.inc (1 : R))) = x
  rw [exactFreeUnit, nativeActualOriginalGlobalSectionColumn_reads a p j split, F.coordinates.apply_symm_apply]

#print axioms nativeActualContractionFreeCoordinatePush
#print axioms nativeActualContractionFreeCoordinateColumn
#print axioms nativeActualContractionFreeCoordinateColumn_reads
end HigherReconstruction.D5ActualAffine
end
