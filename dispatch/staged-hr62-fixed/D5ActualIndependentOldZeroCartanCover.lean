import D5ActualIndependentOldZeroOverCartan

/-! The inherited named charts of the independent old Cartan-origin fibre
are genuine open immersions. Each still has its exact old affine and
Cartan-base pullback square. This does not concern the exceptional fibre
over the maximal ideal of the completed contraction ring. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMNativeBaseChangeAtlas
open HROriginalKMOriginalCartanBase HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev independentOldZeroCartanChart (a : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (IndependentOldZeroCartanChartRing K a))

def independentOldZeroCartanChartIncl (a : Option (Fin 5)) :
    independentOldZeroCartanChart K a ⟶ independentOldZeroCartanScheme K :=
  nativeBaseChangeChartIncl (independentOldZeroCartanData K) a

theorem independentOldZeroCartanChartIncl_open (a : Option (Fin 5)) :
    IsOpenImmersion (independentOldZeroCartanChartIncl K a) :=
  nativeBaseChangeChartIncl_open (independentOldZeroCartanData K) a

theorem independentOldZeroCartanChartIncl_reads_base (a : Option (Fin 5)) :
    independentOldZeroCartanChartIncl K a ≫ independentOldZeroCartanToBase K =
      independentOldZeroCartanChartToBase K a :=
  nativeBaseChangeToBase_reads (independentOldZeroCartanData K) a

theorem independentOldZeroCartanChartIncl_isPullback (a : Option (Fin 5)) :
    IsPullback (independentOldZeroCartanChartIncl K a) (independentOldZeroCartanChartToOld K a)
      (independentOldZeroCartanToOld K) (independentOldWireSixIncl K a) :=
  nativeBaseChangeChart_actualPullback (independentOldZeroCartanData K) a

theorem independentOldZeroCartanChart_overCartan (a : Option (Fin 5)) :
    IsPullback (independentOldZeroCartanChartToOld K a)
      (independentOldZeroCartanChartToBase K a ≫ exactSpecMap (originalWireZeroCartanConstant K))
      (independentOldWireSixIncl K a ≫ independentOldRawWireProjection K ≫ exactSpecMap (originalBToSurface K))
      (exactSpecMap (originalCartanOrigin K)) := by
  have h := (independentOldZeroCartanChart_isPullback K a).paste_vert (originalWireZeroCartan_isPullback K)
  simpa only [Category.assoc] using h

theorem independentOldZeroCartanChart_cover (x : independentOldZeroCartanScheme K) :
    ∃ (a : Option (Fin 5)) (y : independentOldZeroCartanChart K a),
      (independentOldZeroCartanChartIncl K a).base y = x :=
  nativeBaseChangeChart_cover (independentOldZeroCartanData K) x

def independentOldZeroCartanCover : Scheme.OpenCover.{0} (independentOldZeroCartanScheme K) :=
  Scheme.Cover.mkOfCovers (Option (Fin 5)) (independentOldZeroCartanChart K)
    (independentOldZeroCartanChartIncl K) (independentOldZeroCartanChart_cover K)
    (independentOldZeroCartanChartIncl_open K)

#print axioms independentOldZeroCartanChartIncl_open
#print axioms independentOldZeroCartanChartIncl_reads_base
#print axioms independentOldZeroCartanChartIncl_isPullback
#print axioms independentOldZeroCartanChart_overCartan
#print axioms independentOldZeroCartanChart_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
