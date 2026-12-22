import HROriginalKMNamedA34ActualCompletedTerminal
import HROriginalKMNamedA34IntoIndependentOld
import HROriginalKMIndependentOldRawTwoBaseChanges

/-! Read back the actual completed A₃/A₄ inclusions on their contraction
and on the independently constructed old geometry. Both are
canonical compositions already used in the actual Cartesian tower. -/

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedProvenance

open HROriginalKMPrincipalRingScheme
open HROriginalKMNamedA34ActualCompletedTerminal HROriginalKMNamedA34CompletedWholeSpec
open HROriginalKMNamedA34NativeCompletedActualOverlap HROriginalKMNamedA34CompletedChartPresentations
open HROriginalKMNamedA34IntoIndependentOld HROriginalKMIndependentOldRawAtlas
open HROriginalKMSixCompletedToArc HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
open HROriginalKMSixArcToOld HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcGlued
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem originalNamedA34CompletedThird_contraction :
    originalNamedA34CompletedThird c i ≫ originalSixCompletedContraction K c i.1 i.2 =
      exactSpecMap (namedA34ThirdCompletedScalar c i) := by
  rw [originalNamedA34CompletedThird, namedA34ThirdCompletedIncl, Category.assoc,
    originalSixCompletedContraction_reads]
  exact namedA34ActualThirdWholeSpecIso_completed c i (namedA34ActualCompletedOldV c i)

theorem originalNamedA34CompletedFourth_contraction :
    originalNamedA34CompletedFourth c i ≫ originalSixCompletedContraction K c i.1 i.2 =
      exactSpecMap (namedA34FourthCompletedScalar c i) := by
  rw [originalNamedA34CompletedFourth, namedA34FourthCompletedIncl, Category.assoc,
    originalSixCompletedContraction_reads]
  exact namedA34ActualFourthWholeSpecIso_completed c i (namedA34ActualCompletedOldV c i)

private theorem completedSixGlobalToOld_reads (a : Option (Fin 5)) :
    originalSixCompletedIncl K c i.1 i.2 a ≫ originalSixCompletedToArc K c i.1 i.2 ≫ originalSixArcToOld K c =
      originalSixCompletedChartToArc K c i.1 i.2 a ≫ originalSixArcChartToOld K c a ≫ originalSixChartOpen K a := by
  rw [← Category.assoc, originalSixCompletedToArc_reads, Category.assoc, originalSixArcToOld_reads]

theorem originalNamedA34CompletedThird_reads_old :
    originalNamedA34CompletedThird c i ≫ originalSixCompletedToArc K c i.1 i.2 ≫
        originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom = namedA34ThirdIntoIndependentOld c i := by
  let e := (namedA34ActualThirdWholeSpecIso c i (namedA34ActualCompletedOldV c i)).hom
  let a : Option (Fin 5) := some 2
  calc
    _ = e ≫ (originalSixCompletedIncl K c i.1 i.2 a ≫ originalSixCompletedToArc K c i.1 i.2 ≫
          originalSixArcToOld K c) ≫ (nativeToIndependentOldRawIso K).hom := by
      simp only [e, a, originalNamedA34CompletedThird, namedA34ThirdCompletedIncl, Category.assoc]
    _ = (e ≫ originalSixCompletedChartToArc K c i.1 i.2 a ≫ originalSixArcChartToOld K c a) ≫
          originalSixChartOpen K a ≫ (nativeToIndependentOldRawIso K).hom := by
      rw [completedSixGlobalToOld_reads]
      simp only [Category.assoc]
    _ = _ := by
      dsimp only [e, a]
      rw [namedA34ActualThirdWholeSpecIso_old]
      rfl

theorem originalNamedA34CompletedFourth_reads_old :
    originalNamedA34CompletedFourth c i ≫ originalSixCompletedToArc K c i.1 i.2 ≫
        originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom = namedA34FourthIntoIndependentOld c i := by
  let e := (namedA34ActualFourthWholeSpecIso c i (namedA34ActualCompletedOldV c i)).hom
  let a : Option (Fin 5) := some 3
  calc
    _ = e ≫ (originalSixCompletedIncl K c i.1 i.2 a ≫ originalSixCompletedToArc K c i.1 i.2 ≫
          originalSixArcToOld K c) ≫ (nativeToIndependentOldRawIso K).hom := by
      simp only [e, a, originalNamedA34CompletedFourth, namedA34FourthCompletedIncl, Category.assoc]
    _ = (e ≫ originalSixCompletedChartToArc K c i.1 i.2 a ≫ originalSixArcChartToOld K c a) ≫
          originalSixChartOpen K a ≫ (nativeToIndependentOldRawIso K).hom := by
      rw [completedSixGlobalToOld_reads]
      simp only [Category.assoc]
    _ = _ := by
      dsimp only [e, a]
      rw [namedA34ActualFourthWholeSpecIso_old]
      rfl

#print axioms originalNamedA34CompletedThird_contraction
#print axioms originalNamedA34CompletedFourth_contraction
#print axioms originalNamedA34CompletedThird_reads_old
#print axioms originalNamedA34CompletedFourth_reads_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedProvenance
