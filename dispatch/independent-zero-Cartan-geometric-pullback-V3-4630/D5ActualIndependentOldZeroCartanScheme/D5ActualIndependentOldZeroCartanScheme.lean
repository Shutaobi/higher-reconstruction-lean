import D5ActualIndependentOldZeroCartanChart
import HROriginalKMNativeBaseChangeAtlasCartesian

/-! The literal zero-Cartan fiber of the old independent raw
graph, glued from its six actual affine fibers. The real projection
to the original graph is Cartesian over the zero-Cartan zone of
the same old Wire, without substituting the completed central model. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMNativeBaseChangeAtlas HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

def independentOldZeroCartanData : ChartData (independentOldWireSixCover K)
    (independentOldRawWireProjection K) (exactSpecMap (originalWireZeroCartanQuotient K)) where
  chart a := Spec (CommRingCat.of (IndependentOldZeroCartanChartRing K a))
  old := independentOldZeroCartanChartToOld K
  scalar := independentOldZeroCartanChartToBase K
  localCartesian := independentOldZeroCartanChart_isPullback K

abbrev independentOldZeroCartanScheme : Scheme.{u} := nativeBaseChanged (independentOldZeroCartanData K)

abbrev independentOldZeroCartanToOld : independentOldZeroCartanScheme K ⟶ independentOldRawScheme K :=
  nativeBaseChangeToOld (independentOldZeroCartanData K)

abbrev independentOldZeroCartanToBase : independentOldZeroCartanScheme K ⟶ Spec (CommRingCat.of (OriginalWireZeroCartanRing K)) :=
  nativeBaseChangeToBase (independentOldZeroCartanData K)

theorem independentOldZeroCartan_isPullback :
    IsPullback (independentOldZeroCartanToOld K) (independentOldZeroCartanToBase K)
      (independentOldRawWireProjection K) (exactSpecMap (originalWireZeroCartanQuotient K)) :=
  nativeBaseChange_isPullback (independentOldZeroCartanData K)

#print axioms independentOldZeroCartan_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
