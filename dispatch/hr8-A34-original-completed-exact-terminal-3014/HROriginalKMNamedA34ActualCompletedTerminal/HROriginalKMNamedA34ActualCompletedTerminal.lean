import HROriginalKMNamedA34NativeCompletedActualOverlap
import D5GeoKMOriginalFirstVCompletedW4Pushout

/-! Discharge the internal old V interface with the independent
completed one-variable presentation. The result has no extra geometric
hypotheses: the given marked named A₃/A₄ affine charts meet in the actual
completed six-chart scheme along the original q₃ / p₄ principal opens. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34ActualCompletedTerminal

open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens
open HROriginalFirstVWireSide HROriginalKMSixCompletedGlued
open HROriginalKMNamedA34CompletedChartPresentations HROriginalKMNamedA34NativeCompletedActualOverlap
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem namedA34ActualCompletedOldV : A34OldVCompletedPushout c i :=
  originalOldV_w4Native_isPushout c i

def originalNamedA34CompletedThird : namedA34ThirdChart c i ⟶ originalSixCompletedGlued K c i.1 i.2 :=
  namedA34ThirdCompletedIncl c i (namedA34ActualCompletedOldV c i)

def originalNamedA34CompletedFourth : namedA34FourthChart c i ⟶ originalSixCompletedGlued K c i.1 i.2 :=
  namedA34FourthCompletedIncl c i (namedA34ActualCompletedOldV c i)

theorem originalNamedA34CompletedThird_open : IsOpenImmersion (originalNamedA34CompletedThird c i) :=
  namedA34ThirdCompletedIncl_open c i (namedA34ActualCompletedOldV c i)

theorem originalNamedA34CompletedFourth_open : IsOpenImmersion (originalNamedA34CompletedFourth c i) :=
  namedA34FourthCompletedIncl_open c i (namedA34ActualCompletedOldV c i)

theorem originalNamedA34CompletedOverlap34_isPullback :
    IsPullback (namedA34ThirdLeg c i) ((namedA34OverlapIso c i).inv ≫ namedA34FourthLeg c i)
      (originalNamedA34CompletedThird c i) (originalNamedA34CompletedFourth c i) :=
  namedA34CompletedActualOverlap34_isPullback c i (namedA34ActualCompletedOldV c i)

theorem originalNamedA34CompletedOverlap43_isPullback :
    IsPullback (namedA34FourthLeg c i) ((namedA34OverlapIso c i).hom ≫ namedA34ThirdLeg c i)
      (originalNamedA34CompletedFourth c i) (originalNamedA34CompletedThird c i) :=
  namedA34CompletedActualOverlap43_isPullback c i (namedA34ActualCompletedOldV c i)

#print axioms namedA34ActualCompletedOldV
#print axioms originalNamedA34CompletedThird_open
#print axioms originalNamedA34CompletedFourth_open
#print axioms originalNamedA34CompletedOverlap34_isPullback
#print axioms originalNamedA34CompletedOverlap43_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34ActualCompletedTerminal
