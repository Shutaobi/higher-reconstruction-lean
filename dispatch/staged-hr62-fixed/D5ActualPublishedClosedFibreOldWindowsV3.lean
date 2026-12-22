import D5ActualPublishedClosedFibreChartOldPullback
import HROriginalKMNativePullbackRange
import HROriginalKMClosedFibreFiniteIntersectionAffine

/-! The exact old open for each face of the original nonreduced
closed fibre. The target is literally the finite open in the
checked [01XD] input, with the same six marked indices. -/
open AlgebraicGeometry CategoryTheory
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre

open GenericDoubleRoot Weyl Singular
open HROriginalKMIndependentOldRawAtlas HROriginalKMCompletedAffineOverIndependentOld
open HROriginalKMSixChartSurfaceRingDiagram HROriginalSecondSixthGlue
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange

universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem actualOldKappaChart_isOpen (a : Option (Fin 5)) :
    IsOpenImmersion (originalSixChartIntoIndependentOld K a) := by
  letI : IsOpenImmersion (originalSixChartOpen K a) := by
    cases a with
    | none => exact literalSixChartIncl_open K none
    | some r => exact literalSixChartIncl_open K (some r)
  unfold originalSixChartIntoIndependentOld
  infer_instance

def actualOldKappaChartWindow (a : Option (Fin 5)) : (independentOldRawScheme K).Opens :=
  letI := actualOldKappaChart_isOpen K a
  (originalSixChartIntoIndependentOld K a).opensRange

def actualOldKappaFiniteWindow (I : Finset (Option (Fin 5))) : (independentOldRawScheme K).Opens :=
  I.inf (actualOldKappaChartWindow K)

variable (c i : K) (hi : i ^ 2 = -1)

private def actualPublishedKappaChartWindow (a : Option (Fin 5)) :
    (publishedCompletedFieldFibre K c i hi (residue c)).Opens :=
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) a
  (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).opensRange

theorem actualPublishedKappaChartWindow_originalOld (a : Option (Fin 5)) :
    actualPublishedKappaChartWindow K c i hi a =
      actualCompletedKappaToIndependentOld K c i hi ⁻¹ᵁ actualOldKappaChartWindow K a := by
  letI := actualOldKappaChart_isOpen K a
  apply SetLike.coe_injective
  exact nativePullback_range (actualPublishedClosedFibreChart_originalOld_isPullback K c i hi a)

theorem actualPublishedKappaFiniteWindow_originalOld (I : Finset (Option (Fin 5))) :
    publishedClosedFibreFiniteOpen K c i hi I =
      actualCompletedKappaToIndependentOld K c i hi ⁻¹ᵁ actualOldKappaFiniteWindow K I := by
  classical
  change I.inf (actualPublishedKappaChartWindow K c i hi) =
    actualCompletedKappaToIndependentOld K c i hi ⁻¹ᵁ (I.inf (actualOldKappaChartWindow K))
  induction I using Finset.induction_on with
  | empty =>
    change (⊤ : (publishedCompletedFieldFibre K c i hi (residue c)).Opens) =
      actualCompletedKappaToIndependentOld K c i hi ⁻¹ᵁ (⊤ : (independentOldRawScheme K).Opens)
    rfl
  | @insert a I ha hI =>
    rw [Finset.inf_insert, Finset.inf_insert, actualPublishedKappaChartWindow_originalOld, hI]
    rfl

#print axioms actualPublishedKappaChartWindow_originalOld
#print axioms actualPublishedKappaFiniteWindow_originalOld

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
