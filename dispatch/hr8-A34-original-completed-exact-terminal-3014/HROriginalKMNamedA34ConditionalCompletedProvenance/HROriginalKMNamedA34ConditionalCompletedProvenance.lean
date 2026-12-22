import HROriginalKMNamedA34NativeCompletedActualOverlap
import HROriginalKMNamedA34IntoIndependentOld
import HROriginalKMIndependentOldRawTwoBaseChanges

/-! Read back the actual completed A₃/A₄ inclusions on their contraction
and on the independently constructed old geometry. Both are
canonical compositions already used in the actual Cartesian tower. -/

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34ConditionalCompletedProvenance

open HROriginalKMPrincipalRingScheme
open HROriginalKMNamedA34CompletedWholeSpec
open HROriginalKMNamedA34NativeCompletedActualOverlap HROriginalKMNamedA34CompletedChartPresentations
open HROriginalKMNamedA34IntoIndependentOld HROriginalKMIndependentOldRawAtlas
open HROriginalKMSixCompletedToArc HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
open HROriginalKMSixArcToOld HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcGlued
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (hV : A34OldVCompletedPushout c i)

theorem namedA34ConditionalThird_contraction :
    namedA34ThirdCompletedIncl c i hV ≫ originalSixCompletedContraction K c i.1 i.2 =
      exactSpecMap (namedA34ThirdCompletedScalar c i) := by
  rw [namedA34ThirdCompletedIncl, Category.assoc,
    originalSixCompletedContraction_reads]
  exact namedA34ActualThirdWholeSpecIso_completed c i hV

theorem namedA34ConditionalFourth_contraction :
    namedA34FourthCompletedIncl c i hV ≫ originalSixCompletedContraction K c i.1 i.2 =
      exactSpecMap (namedA34FourthCompletedScalar c i) := by
  rw [namedA34FourthCompletedIncl, Category.assoc,
    originalSixCompletedContraction_reads]
  exact namedA34ActualFourthWholeSpecIso_completed c i hV

private theorem completedSixGlobalToOld_reads (a : Option (Fin 5)) :
    originalSixCompletedIncl K c i.1 i.2 a ≫ originalSixCompletedToArc K c i.1 i.2 ≫ originalSixArcToOld K c =
      originalSixCompletedChartToArc K c i.1 i.2 a ≫ originalSixArcChartToOld K c a ≫ originalSixChartOpen K a := by
  rw [← Category.assoc, originalSixCompletedToArc_reads, Category.assoc, originalSixArcToOld_reads]

theorem namedA34ConditionalThird_reads_old :
    namedA34ThirdCompletedIncl c i hV ≫ originalSixCompletedToArc K c i.1 i.2 ≫
        originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom = namedA34ThirdIntoIndependentOld c i := by
  let e := (namedA34ActualThirdWholeSpecIso c i hV).hom
  let a : Option (Fin 5) := some 2
  calc
    _ = e ≫ (originalSixCompletedIncl K c i.1 i.2 a ≫ originalSixCompletedToArc K c i.1 i.2 ≫
          originalSixArcToOld K c) ≫ (nativeToIndependentOldRawIso K).hom := by
      simp only [e, a, namedA34ThirdCompletedIncl, Category.assoc]
    _ = (e ≫ originalSixCompletedChartToArc K c i.1 i.2 a ≫ originalSixArcChartToOld K c a) ≫
          originalSixChartOpen K a ≫ (nativeToIndependentOldRawIso K).hom := by
      rw [completedSixGlobalToOld_reads]
      simp only [Category.assoc]
    _ = _ := by
      simp only [e, a, namedA34ActualThirdWholeSpecIso_old, namedA34ThirdIntoIndependentOld]

theorem namedA34ConditionalFourth_reads_old :
    namedA34FourthCompletedIncl c i hV ≫ originalSixCompletedToArc K c i.1 i.2 ≫
        originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom = namedA34FourthIntoIndependentOld c i := by
  let e := (namedA34ActualFourthWholeSpecIso c i hV).hom
  let a : Option (Fin 5) := some 3
  calc
    _ = e ≫ (originalSixCompletedIncl K c i.1 i.2 a ≫ originalSixCompletedToArc K c i.1 i.2 ≫
          originalSixArcToOld K c) ≫ (nativeToIndependentOldRawIso K).hom := by
      simp only [e, a, namedA34FourthCompletedIncl, Category.assoc]
    _ = (e ≫ originalSixCompletedChartToArc K c i.1 i.2 a ≫ originalSixArcChartToOld K c a) ≫
          originalSixChartOpen K a ≫ (nativeToIndependentOldRawIso K).hom := by
      rw [completedSixGlobalToOld_reads]
      simp only [Category.assoc]
    _ = _ := by
      simp only [e, a, namedA34ActualFourthWholeSpecIso_old, namedA34FourthIntoIndependentOld]

#print axioms namedA34ConditionalThird_contraction
#print axioms namedA34ConditionalFourth_contraction
#print axioms namedA34ConditionalThird_reads_old
#print axioms namedA34ConditionalFourth_reads_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34ConditionalCompletedProvenance
