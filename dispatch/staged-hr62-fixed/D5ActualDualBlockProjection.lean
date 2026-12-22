import D5ActualDualViaFunctionalBlockSections
import D5ActualMeetInsideMorphismRead
import D5ActualMeetEndValueAtGlobalSectionMorph
import D5ActualUnitInclusionFromGlobalSection

/-! The original inclusion j gives evaluation at j(1) on the
constructed dual. Both operands are on the same actual open and
no dual projection is supplied as an independent choice. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualDualBlockProjection (j : nativeStructureModule X ⟶ T) :
    nativeActualDualViaFunctionalBlock T ⟶ nativeStructureModule X :=
  let B := nativeActualFunctionalBlockAmbient T
  let jB := j ≫ nativeActualFunctionalBlockBundleInclusion T
  let m : chartSections (⊤ : X.Opens) B := jB.val.app (op ⊤) (1 : chartRing (⊤ : X.Opens))
  kernel.ι (nativeActualFunctionalBlockKernelMap T) ≫
    nativeActualMeetEndValueAtGlobalSectionMorph B m ≫
      (Limits.prod.fst : B ⟶ nativeStructureModule X)

theorem nativeActualDualBlockProjection_sections
    (W : X.Opens) (j : nativeStructureModule X ⟶ T)
    (x : chartSections W (nativeActualDualViaFunctionalBlock T)) :
    (nativeActualDualBlockProjection j).val.app (op W) x =
      nativeActualMeetInsideMorphismRead W W le_rfl (nativeActualDualSectionMeetHom T W x)
        (j.val.app (op W) (1 : chartRing W)) := by
  let B := nativeActualFunctionalBlockAmbient T
  let jB := j ≫ nativeActualFunctionalBlockBundleInclusion T
  let pO : B ⟶ nativeStructureModule X := Limits.prod.fst
  let m : chartSections (⊤ : X.Opens) B := jB.val.app (op ⊤) (1 : chartRing (⊤ : X.Opens))
  let f := (kernel.ι (nativeActualFunctionalBlockKernelMap T)).val.app (op W) x
  have hf : nativeActualDualSectionMeetHom T W x = nativeActualMeetFunctionalOutOfBlock T W f :=
    congrArg (nativeActualMeetFunctionalOutOfBlock T W) (nativeActualDualSectionFixedBlock_reads T W x)
  have hm : nativeActualSectionsRestriction ⊤ W le_top B m =
      jB.val.app (op W) (1 : chartRing W) := originalUnitInclusion_restrict jB ⊤ W le_top
  change pO.val.app (op W) ((nativeActualMeetEndValueAtGlobalSectionMorph B m).val.app (op W) f) = _
  rw [hf, nativeActualMeetEndValueAtGlobalSectionMorph_sections, hm]
  simp only [nativeActualMeetFunctionalOutOfBlock, nativeActualMeetInsideMorphismRead_comp,
    nativeActualMeetInsideMorphismRead_global, nativeActualMeetInsideMorphismRead_end]
  rfl

#print axioms nativeActualDualBlockProjection
#print axioms nativeActualDualBlockProjection_sections
end HigherReconstruction.D5ActualAffine
end
