import HROriginalKMNamedA34CompletedChartPresentations
import HROriginalKMOriginalCompletedChartCanonicalIso
import HROriginalKMNamedA34SpecSpecialization
import HROriginalKMSixCompletedContraction
import HROriginalKMSixArcToOld

/-! The two whole named A₃/A₄ charts are compared separately from
the ordered pair. Both reads go to the actual old or completed affine
target. This avoids casting the type of an ordered tensor intersection
onto an explicit localization ring. -/

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedWholeSpec

open GenericDoubleRoot
open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens
open OriginalRatioAmbient.HROriginalKMNamedA34SpecSpecialization
open HROriginalKMNamedA34CompletedChartPresentations
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalKMOriginalCompletedChartCanonicalIso HROriginalKMPrincipalRingScheme
open HROriginalKMSixArcToOld HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
universe u

def a34SpecRingIso {R S : CommRingCat.{u}} (e : R ≅ S) : Spec S ≅ Spec R where
  hom := Spec.map e.hom
  inv := Spec.map e.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (hV : A34OldVCompletedPushout c i)

local notation "a₃" => (some (2 : Fin 5))
local notation "a₄" => (some (3 : Fin 5))

private def completedThirdRingIso :=
  originalCompletedChartCanonicalIso c (originalSixSurfaceWhole K a₃) i.1 i.2
    (OriginalRatioAmbient.namedA34ChartThirdRead c i) (namedA34ThirdCompletedScalar c i)
      (namedA34ThirdChart_completed_pushout c i hV)

private def completedFourthRingIso :=
  originalCompletedChartCanonicalIso c (originalSixSurfaceWhole K a₄) i.1 i.2
    (OriginalRatioAmbient.namedA34ChartFourthRead c i) (namedA34FourthCompletedScalar c i)
      (namedA34FourthChart_completed_pushout c i hV)

def namedA34ActualThirdWholeSpecIso : namedA34ThirdChart c i ≅ completedSixChart K c i.1 i.2 a₃ :=
  a34SpecRingIso (completedThirdRingIso c i hV)

def namedA34ActualFourthWholeSpecIso : namedA34FourthChart c i ≅ completedSixChart K c i.1 i.2 a₄ :=
  a34SpecRingIso (completedFourthRingIso c i hV)

theorem namedA34ActualThirdWholeSpecIso_old :
    (namedA34ActualThirdWholeSpecIso c i hV).hom ≫
        originalSixCompletedChartToArc K c i.1 i.2 a₃ ≫ originalSixArcChartToOld K c a₃ =
      namedA34ChartThirdSpecialization c i := by
  simp only [namedA34ActualThirdWholeSpecIso, a34SpecRingIso, originalSixCompletedChartToArc,
    originalSixArcChartToOld, namedA34ChartThirdSpecialization, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map f) (originalCompletedChartCanonicalIso_old c (originalSixSurfaceWhole K a₃) i.1 i.2
    (OriginalRatioAmbient.namedA34ChartThirdRead c i) (namedA34ThirdCompletedScalar c i)
    (namedA34ThirdChart_completed_pushout c i hV))

theorem namedA34ActualFourthWholeSpecIso_old :
    (namedA34ActualFourthWholeSpecIso c i hV).hom ≫
        originalSixCompletedChartToArc K c i.1 i.2 a₄ ≫ originalSixArcChartToOld K c a₄ =
      namedA34ChartFourthSpecialization c i := by
  simp only [namedA34ActualFourthWholeSpecIso, a34SpecRingIso, originalSixCompletedChartToArc,
    originalSixArcChartToOld, namedA34ChartFourthSpecialization, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map f) (originalCompletedChartCanonicalIso_old c (originalSixSurfaceWhole K a₄) i.1 i.2
    (OriginalRatioAmbient.namedA34ChartFourthRead c i) (namedA34FourthCompletedScalar c i)
    (namedA34FourthChart_completed_pushout c i hV))

theorem namedA34ActualThirdWholeSpecIso_completed :
    (namedA34ActualThirdWholeSpecIso c i hV).hom ≫ originalSixCompletedLocalContraction K c i.1 i.2 a₃ =
      exactSpecMap (namedA34ThirdCompletedScalar c i) := by
  simp only [namedA34ActualThirdWholeSpecIso, a34SpecRingIso, originalSixCompletedLocalContraction, exactSpecMap, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map f) (originalCompletedChartCanonicalIso_completed c (originalSixSurfaceWhole K a₃) i.1 i.2
    (OriginalRatioAmbient.namedA34ChartThirdRead c i) (namedA34ThirdCompletedScalar c i)
    (namedA34ThirdChart_completed_pushout c i hV))

theorem namedA34ActualFourthWholeSpecIso_completed :
    (namedA34ActualFourthWholeSpecIso c i hV).hom ≫ originalSixCompletedLocalContraction K c i.1 i.2 a₄ =
      exactSpecMap (namedA34FourthCompletedScalar c i) := by
  simp only [namedA34ActualFourthWholeSpecIso, a34SpecRingIso, originalSixCompletedLocalContraction, exactSpecMap, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map f) (originalCompletedChartCanonicalIso_completed c (originalSixSurfaceWhole K a₄) i.1 i.2
    (OriginalRatioAmbient.namedA34ChartFourthRead c i) (namedA34FourthCompletedScalar c i)
    (namedA34FourthChart_completed_pushout c i hV))

#print axioms namedA34ActualThirdWholeSpecIso_old
#print axioms namedA34ActualFourthWholeSpecIso_old
#print axioms namedA34ActualThirdWholeSpecIso_completed
#print axioms namedA34ActualFourthWholeSpecIso_completed

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedWholeSpec
