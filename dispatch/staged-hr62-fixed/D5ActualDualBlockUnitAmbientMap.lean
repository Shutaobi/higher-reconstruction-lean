import D5ActualMeetFunctionalFixedBlock
import D5ActualMeetFunctionalRankOneMorphism
import D5ActualMeetFunctionalRankOneMarkedComposite

/-! The structure-arrow for the dual mark, before factoring through
the fixed block, sends 1 to the literal original functional p.
The same O × T projections are used, with opposite mark roles. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualDualUnitAmbientMap (p : T ⟶ nativeStructureModule X) :
    nativeStructureModule X ⟶ nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T) :=
  nativeActualFunctionalBlockUnitInclusion T ≫
    nativeActualFunctionalRankOneMorphism
      ((Limits.prod.snd : nativeActualFunctionalBlockAmbient T ⟶ T) ≫ p)

theorem nativeActualDualUnitAmbientMap_one (W : X.Opens) (p : T ⟶ nativeStructureModule X) :
    ((nativeActualDualUnitAmbientMap p).val.app (op W) (1 : chartRing W) :
        End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T))) =
      nativeActualMeetFunctionalIntoBlock T W (nativeActualMeetCoefficientModuleMap W p) := by
  let B := nativeActualFunctionalBlockAmbient T
  let pB : B ⟶ nativeStructureModule X := (Limits.prod.snd : B ⟶ T) ≫ p
  let j := nativeActualFunctionalBlockUnitInclusion T
  let m : chartSections W B := j.val.app (op W) (1 : chartRing W)
  calc
    _ = nativeActualMeetFunctionalRankOne W pB m :=
      nativeActualFunctionalRankOneMorphism_sections W pB m
    _ = nativeActualMeetCoefficientModuleMap W (pB ≫ j) :=
      nativeActualMeetFunctionalRankOne_unitSection W pB j
    _ = _ := by
      simp only [pB, j, nativeActualMeetCoefficientModuleMap_comp,
        nativeActualMeetFunctionalIntoBlock, Category.assoc]

#print axioms nativeActualDualUnitAmbientMap
#print axioms nativeActualDualUnitAmbientMap_one
end HigherReconstruction.D5ActualAffine
end
