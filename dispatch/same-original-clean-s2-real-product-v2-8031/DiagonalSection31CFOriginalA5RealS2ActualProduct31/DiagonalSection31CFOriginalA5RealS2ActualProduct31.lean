import HigherReconstruction.HRMarkedCFRealActualProductFromContinuous31
import HigherReconstruction.DiagonalSection31CFOriginalA5FactorVolumeFubini31

/-! The actual clean S₂ continuous-chart application, with the two
coordinate integration laws now obtained from the literal real product
measure. Only the true geometric pullback comparison remains an input.
The case without a Clean graph is a separate all-face determinant route. -/
noncomputable section
open scoped MeasureTheory
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus MeasureTheory

attribute [local instance] cf31OriginalFactorMeasurableSpace31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (V : F.Local (K := ℝ))

/-- The real product coordinates are the same factors used by 3243,
including the point factor when all its labels are ground. -/
def cf31RealS2ExactProductIntegral31 (f : CFRealActualLabeledProductDomain31 (K := ℝ) F h → ℝ) : ℝ :=
  ∫ p, f p ∂((cf31OriginalFactorVolume31 (cfRealNearInner31 F h)).prod
    (cf31OriginalFactorVolume31 (cfRealNearOuter31 F h)))

theorem cf31RealS2ExactProductIntegral_neg31 (f : CFRealActualLabeledProductDomain31 (K := ℝ) F h → ℝ) :
    cf31RealS2ExactProductIntegral31 F h (-f) = -cf31RealS2ExactProductIntegral31 F h f := by
  unfold cf31RealS2ExactProductIntegral31
  exact integral_neg' _

theorem cf31RealS2ExactProductIntegral_fubini31 :
    cf31RealS2ExactProductIntegral31 F h
        (fun p => (cfRealNearInner31 F h).density p.1 * (cfRealNearOuter31 F h).density p.2) =
      (cfRealNearInner31 F h).integral actualRealAnalytic31 (cfRealNearInner31 F h).density *
      (cfRealNearOuter31 F h).integral actualRealAnalytic31 (cfRealNearOuter31 F h).density :=
  by
    unfold cf31RealS2ExactProductIntegral31
    exact cf31OriginalFactorVolume_fubini31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h) _ _

def cf31RealS2Integrals_fromActualProduct31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualCompactChart31 F h V C)
    (pull : V.integrate (fun x => (V.rows x).det) =
      cf31RealS2ExactProductIntegral31 F h ((fun x => (V.rows x).det) ∘ D.chart)) :
    CFRealActualChartIntegrals31 F (cfActualRealFaceLabels31 F) h V actualRealAnalytic31 C :=
  cfRealActualIntegralsFromCompactChart31 F h V actualRealAnalytic31 C D
    (cf31RealS2ExactProductIntegral31 F h) pull
    (cf31RealS2ExactProductIntegral_neg31 F h _)
    (cf31RealS2ExactProductIntegral_fubini31 F h)

#print axioms cf31RealS2ExactProductIntegral_neg31
#print axioms cf31RealS2ExactProductIntegral_fubini31
#print axioms cf31RealS2Integrals_fromActualProduct31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
