import HigherReconstruction.DiagonalSection31CFOriginalA8OrientedChartPiece31
import HigherReconstruction.DiagonalSection31CFActualOpenA8AbsoluteMass31

/-! A finite disjoint read of the published compact top-form integral
in oriented chart pieces supplies the original open A.8 L¹ property
and signed weight. The atlas pieces, coefficient reads and geometric
compact integral are inputs; there is no compactification constructor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped BigOperators Classical

variable {b n : ℕ}

/-- A finite measurable partition by pieces of the compact charts,
after the top-dimensional null boundary has been removed. The signed
value I is read in those compact chart coordinates, not in the desired
native open Lebesgue integral. -/
theorem cf31ActualA8_of_publishedOrientedChartRead31 {ι : Type*} [Fintype ι]
    (G : Graph b n)
    (s : ι → Set (Chart ℝ b n)) (f : ι → Chart ℝ b n → Chart ℝ b n)
    (F : ι → Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : ι → Chart ℝ b n → ℝ) (I : ℝ)
    (hs : ∀ j, MeasurableSet (s j))
    (hf : ∀ j, Set.InjOn (f j) (s j))
    (hd : ∀ j y, y ∈ s j → HasFDerivWithinAt (f j) (F j y) (s j) y)
    (hpos : ∀ j y, y ∈ s j → 0 < (F j y).det)
    (hread : ∀ j y, y ∈ s j → a j y =
      cf31NormalizedA8WedgeEval G (f j y) (fun k => F j y (Pi.single k 1)))
    (hL : ∀ j, IntegrableOn (a j) (s j) (actualRealSlotVolume31 b n))
    (hcover : (⋃ j, f j '' s j) = actualRealChartDomain31 b n)
    (hdisj : Pairwise (fun i j => Disjoint (f i '' s i) (f j '' s j)))
    (hcmp : I = ∑ j, ∫ y in s j, a j y ∂(actualRealSlotVolume31 b n)) :
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) ∧
      cf31ActualOpenA8AbsoluteMeasure G Set.univ < ⊤ ∧
      (actualRealAnalytic31.volumes b n).weight G = I := by
  let μ := actualRealSlotVolume31 b n
  let D := cf31AmbientNormalizedA8 G
  let t : ι → Set (Chart ℝ b n) := fun j => f j '' s j
  have hp (j : ι) : IntegrableOn D (t j) μ ∧
      (∫ x in t j, D x ∂μ) = ∫ y in s j, a j y ∂μ :=
    cf31ActualA8_orientedChartPiece31 G (s j) (f j) (F j) (a j)
      (hs j) (hf j) (hd j) (hpos j) (hread j) (hL j)
  have ht (j : ι) : MeasurableSet (t j) :=
    measurable_image_of_fderivWithin (hs j) (hd j) (hf j)
  have hU : (⋃ j, t j) = actualRealChartDomain31 b n := hcover
  have hi : IntegrableOn D (actualRealChartDomain31 b n) μ := by
    rw [← hU]
    exact integrableOn_finite_iUnion.2 (fun j => (hp j).1)
  have hnative := (cf31AmbientNormalizedA8_integrable_iff G).1 hi
  refine ⟨hnative,
    (cf31ActualOpenA8_integrable_iff_finiteAbsoluteMass G hnative.1).1 hnative, ?_⟩
  have hsum : (∫ x in actualRealChartDomain31 b n, D x ∂μ) =
      ∑ j, ∫ x in t j, D x ∂μ := by
    rw [← hU]
    exact integral_iUnion_fintype ht hdisj (fun j => (hp j).1)
  rw [actualRealAnalytic_printedA8Weight31]
  calc
    _ = ∫ x in actualRealChartDomain31 b n, D x ∂μ :=
      actualRealChartIntegral_eq_setIntegral31 b n D
    _ = ∑ j, ∫ x in t j, D x ∂μ := hsum
    _ = ∑ j, ∫ y in s j, a j y ∂μ :=
      Finset.sum_congr rfl (fun j _ => (hp j).2)
    _ = I := hcmp.symm

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31ActualA8_of_publishedOrientedChartRead31
