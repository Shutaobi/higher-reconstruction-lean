import D5ActualIndependentOldZeroCartanChart
import HROriginalKMIndependentOldCartanFlatCharts

/-! Each of the six actual independent old zero-Cartan chart rings,
with its existing two maps, is the literal Cartan-origin pullback of
the original chart's already checked Cartan scalar. The square over
Wire is pasted with the genuine original zero-Cartan scalar square. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open HROriginalKMPrincipalRingScheme HROriginalPublishedIndependentCartan
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldZeroCartanChart_overOriginalCartan (a : Option (Fin 5)) :
    IsPullback (independentOldZeroCartanChartToOld K a)
      (independentOldZeroCartanChartToBase K a ≫ exactSpecMap (originalWireZeroCartanConstant K))
      (Spec.map (independentOldCartanChartScalar K a))
      (exactSpecMap (originalCartanOrigin K)) := by
  have hread : (independentOldWireSixIncl K a ≫ independentOldRawWireProjection K) ≫
      exactSpecMap (originalBToSurface K) = Spec.map (independentOldCartanChartScalar K a) := by
    rw [Category.assoc]
    exact independentOldCartanChart_reads K a
  rw [← hread]
  exact (independentOldZeroCartanChart_isPullback K a).paste_vert
    (originalWireZeroCartan_isPullback K)

#print axioms independentOldZeroCartanChart_overOriginalCartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
