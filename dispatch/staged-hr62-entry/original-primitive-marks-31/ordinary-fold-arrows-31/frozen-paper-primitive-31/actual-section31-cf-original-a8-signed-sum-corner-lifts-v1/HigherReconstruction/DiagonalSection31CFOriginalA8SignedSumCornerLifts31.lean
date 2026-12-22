import HigherReconstruction.DiagonalSection31CFOriginalA8SignedChartPiece31
import HigherReconstruction.DiagonalSection31CFOriginalA8ChartPieceAbsoluteL131
import HigherReconstruction.DiagonalSection31CFOriginalA8CornerLiftCell31
import HigherReconstruction.DiagonalSection31CFActualRealPrintedA8Weight31

/-! Sum over the actual disjoint measurable images in the printed A.8
chart. The original per-piece oriented coefficient is integrated over
the same strict cell with only its own top-null corner boundary added.
There is no coordinate-independent compact integral or Stokes input,
and the compact chart images are not assumed disjoint on their boundary. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped BigOperators

variable {b n : ℕ}

theorem cf31ActualA8_signedSumOverCornerLifts31 {ι : Type*} [Fintype ι]
    (G : Graph b n) (C : ι → Finset (Slot b n))
    (s K : ι → Set (Chart ℝ b n))
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (F : ι → Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : ι → Chart ℝ b n → ℝ)
    (hs : ∀ i, MeasurableSet (s i)) (hK : ∀ i, IsCompact (K i))
    (hsK : ∀ i, s i ⊆ K i) (hstrict : ∀ i, s i ⊆ cf31A8CornerStrict (C i))
    (hf : ∀ i, Set.InjOn (f i) (s i))
    (hd : ∀ i y, y ∈ s i → HasFDerivWithinAt (f i) (F i y) (s i) y)
    (hread : ∀ i y, y ∈ s i → a i y =
      cf31NormalizedA8WedgeEval G (f i y) (fun q => F i y (Pi.single q 1)))
    (hL : ∀ i, IntegrableOn (a i) (s i) (actualRealSlotVolume31 b n))
    (hcover : (⋃ i, f i '' s i) = actualRealChartDomain31 b n)
    (hdisj : Pairwise (fun i j => Disjoint (f i '' s i) (f j '' s j))) :
    (actualRealAnalytic31.volumes b n).weight G =
      ∑ i, ∫ y in cf31A8CornerLiftCell31 (C i) (s i),
        cf31A8OrientedCoefficient (F i) (a i) y ∂(actualRealSlotVolume31 b n) := by
  let μ := actualRealSlotVolume31 b n
  let D := cf31AmbientNormalizedA8 G
  let t (i : ι) := f i '' s i
  have ht (i : ι) : MeasurableSet (t i) :=
    measurable_image_of_fderivWithin (hs i) (hd i) (hf i)
  have hU : (⋃ i, t i) = actualRealChartDomain31 b n := hcover
  have hp (i : ι) : IntegrableOn D (t i) μ :=
    cf31ActualA8_chartPieceIntegrableOfDerivativeFrame31 G (s i) (f i) (F i) (a i)
      (hs i) (hf i) (hd i) (hread i) (hL i)
  have hsum : (∫ x in actualRealChartDomain31 b n, D x ∂μ) =
      ∑ i, ∫ x in t i, D x ∂μ := by
    rw [← hU]
    exact integral_iUnion_fintype ht hdisj hp
  rw [actualRealAnalytic_printedA8Weight31]
  calc
    _ = ∫ x in actualRealChartDomain31 b n, D x ∂μ :=
      actualRealChartIntegral_eq_setIntegral31 b n D
    _ = ∑ i, ∫ x in t i, D x ∂μ := hsum
    _ = ∑ i, ∫ y in s i, cf31A8OrientedCoefficient (F i) (a i) y ∂μ :=
      Finset.sum_congr rfl fun i _ =>
        cf31ActualA8_signedChartPiece31 G (s i) (f i) (F i) (a i)
          (hs i) (hf i) (hd i) (hread i)
    _ = ∑ i, ∫ y in cf31A8CornerLiftCell31 (C i) (s i),
        cf31A8OrientedCoefficient (F i) (a i) y ∂μ :=
      Finset.sum_congr rfl fun i _ =>
        (cf31A8CornerLiftCell_integral31 (C i) (s i) (K i)
          (cf31A8OrientedCoefficient (F i) (a i)) (hs i) (hsK i) (hK i) (hstrict i)).symm

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31ActualA8_signedSumOverCornerLifts31
