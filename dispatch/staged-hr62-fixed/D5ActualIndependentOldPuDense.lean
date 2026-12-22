import D5ActualIndependentOldWireSixCover
import D5ActualOriginalIndependentOldDenseScheme

/-! The actual common dense scheme lands through the literal old
Pu chart. This uses the specified right leg of the original gluing,
so that this very chart (not another open) is dense in the old Y. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalFirstRefinement HROriginalKMRawWholeDenseAgreement
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldRawDense_factors_none :
    oldVDenseUToPu K ≫ independentOldWireSixIncl K none = independentOldRawDense K := by
  have h : oldVDenseUToPu K ≫ literalSixChartIncl K none = originalSixDenseLanding K :=
    (literalSixChartCommonPullback K).w.symm
  change oldVDenseUToPu K ≫ (literalSixChartIncl K none ≫ (nativeToIndependentOldRawIso K).hom) = _
  rw [← Category.assoc, h]
  exact nativeToIndependentOldRawIso_dense K

theorem independentOldWireSixIncl_none_dense :
    DenseRange (independentOldWireSixIncl K none).base := by
  have hs : Set.range (independentOldRawDense K).base ⊆ Set.range (independentOldWireSixIncl K none).base := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(oldVDenseUToPu K).base x, ?_⟩
    exact congrArg (fun f : independentOldRawDenseSpec K ⟶ independentOldRawScheme K => f.base x)
      (independentOldRawDense_factors_none K)
  intro x
  exact closure_mono hs (independentOldRawDense_denseRange K x)

#print axioms independentOldRawDense_factors_none
#print axioms independentOldWireSixIncl_none_dense
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
