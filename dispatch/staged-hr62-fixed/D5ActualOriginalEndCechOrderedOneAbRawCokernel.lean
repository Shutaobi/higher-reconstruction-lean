import D5ActualOriginalEndCechOrderedOneAbWindow

/-! The ordinary ordered cycle quotient in Ab with its exact class
projection. The actual cokernel is preserved by the existing
integer-module equivalence, not by an assumed exact global sections
functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

attribute [local instance] ModuleCat.hasCokernels_moduleCat

def nativeD5OriginalEndCechOrderedOneAbCokernelIso :
    cokernel (nativeD5OriginalOrderedCechForgetZ.map
      (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T)) ≅
        AddCommGrpCat.of (NativeD5EndCechOrderedRawCohOne K T) :=
  (PreservesCokernel.iso nativeD5OriginalOrderedCechForgetZ
      (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T)).symm ≪≫
    nativeD5OriginalOrderedCechForgetZ.mapIso (nativeD5OriginalEndCechOrderedCokernelOneIso K T)

theorem nativeD5OriginalEndCechOrderedOneAbCokernelIso_π :
    cokernel.π (nativeD5OriginalOrderedCechForgetZ.map
        (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T)) ≫
        (nativeD5OriginalEndCechOrderedOneAbCokernelIso K T).hom =
      nativeD5OriginalOrderedCechForgetZ.map
        (ModuleCat.ofHom (nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T).mkQ) := by
  let F : ModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} := nativeD5OriginalOrderedCechForgetZ
  let b := nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T
  let e := PreservesCokernel.iso F b
  let j := nativeD5OriginalEndCechOrderedCokernelOneIso K T
  have h : F.map (cokernel.π b) ≫ e.hom = cokernel.π (F.map b) :=
    PreservesCokernel.π_iso_hom F b
  change cokernel.π (F.map b) ≫ (e.inv ≫ F.map j.hom) = _
  calc
    _ = F.map (cokernel.π b) ≫ F.map j.hom := by
      rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [← F.map_comp]
      exact congrArg F.map (nativeD5OriginalEndCechOrderedCokernelOneIso_π K T)

#print axioms nativeD5OriginalEndCechOrderedOneAbCokernelIso
#print axioms nativeD5OriginalEndCechOrderedOneAbCokernelIso_π
end HigherReconstruction.D5ActualAffine
end
