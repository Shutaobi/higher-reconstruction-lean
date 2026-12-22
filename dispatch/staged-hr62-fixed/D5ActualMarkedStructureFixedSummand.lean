import D5ActualModuleIdempotentFixedSummand
import D5ActualUnitInclusionFromGlobalSection

/-! The fixed sheaf of the actual marked structure projector is
the original O, and its inclusion is the original chosen j.
This is the extending column once the genuine vertex label is pinned. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMarkedStructure_idem
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    (p ≫ j) ≫ (p ≫ j) = p ≫ j := by
  calc
    _ = p ≫ (j ≫ p) ≫ j := by simp only [Category.assoc]
    _ = _ := by rw [split, Category.id_comp]

def nativeActualMarkedStructure_fixedIso
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    nativeStructureModule X ≅ nativeActualModuleFixedSummand (p ≫ j) := by
  let e : End T := p ≫ j
  let he := nativeActualMarkedStructure_idem j p split
  let I := nativeActualModuleFixedInclusion e
  let P := nativeActualModuleFixedProjection e he
  refine ⟨j ≫ P, I ≫ p, ?_, ?_⟩
  · calc
      _ = j ≫ (P ≫ I) ≫ p := by simp only [Category.assoc]
      _ = j ≫ e ≫ p := by rw [nativeActualModuleFixedProjection_projector]
      _ = (j ≫ p) ≫ (j ≫ p) := by simp only [e, Category.assoc]
      _ = _ := by rw [split, Category.id_comp]
  · calc
      _ = (I ≫ e) ≫ P := by simp only [e, Category.assoc]
      _ = I ≫ P := by rw [nativeActualModuleFixedInclusion_reads]
      _ = _ := nativeActualModuleFixedInclusion_split e he

theorem nativeActualMarkedStructure_fixedIso_reads_unit
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    (nativeActualMarkedStructure_fixedIso j p split).hom ≫
      nativeActualModuleFixedInclusion (p ≫ j) = j := by
  change (j ≫ nativeActualModuleFixedProjection (p ≫ j) (nativeActualMarkedStructure_idem j p split)) ≫
    nativeActualModuleFixedInclusion (p ≫ j) = j
  rw [Category.assoc, nativeActualModuleFixedProjection_projector, ← Category.assoc, split, Category.id_comp]

#print axioms nativeActualMarkedStructure_fixedIso
#print axioms nativeActualMarkedStructure_fixedIso_reads_unit
end HigherReconstruction.D5ActualAffine
end
