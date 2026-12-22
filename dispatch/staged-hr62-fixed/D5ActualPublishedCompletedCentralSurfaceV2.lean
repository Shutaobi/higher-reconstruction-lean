import D5ActualOriginalCompletedChartCentralCut
import HROriginalKMPublishedCompletedSixAtlas
import HROriginalKMNativeBaseChangeAtlasCartesian

/-! The exact t=0 central surface of the independent completed original contraction.
Glue the six true principal-quotient squares over its fixed published open cover.
The actual two projections are Cartesian by all-test-scheme descent, without
an arbitrary HasPullback instance for schemes. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCentralCut
open GenericDoubleRoot Weyl Singular
open HROriginalChartCentralCut HROriginalKMPrincipalRingScheme
open Moment.Transfer.GeometryMap.Reduction
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMNativeBaseChangeAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local notation "πc" => publishedIndependentCompletedContraction K c i hi
def publishedCompletedCentralBaseMap :
    Spec (CommRingCat.of (centralRing K)) ⟶ Spec (CommRingCat.of (Local.BaseRing c)) :=
  exactSpecMap (timeMap c).q

abbrev publishedCompletedCentralCutChart (a : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (originalCompletedCentralChartRing c (originalSixSurfaceWhole K a) i hi))

abbrev publishedCompletedCentralCutChart_toCompleted (a : Option (Fin 5)) :
    publishedCompletedCentralCutChart K c i hi a ⟶ completedSixChart K c i hi a :=
  exactSpecMap (originalCompletedCentralChartProjection c (originalSixSurfaceWhole K a) i hi)

abbrev publishedCompletedCentralCutChart_toCentral (a : Option (Fin 5)) :
    publishedCompletedCentralCutChart K c i hi a ⟶ Spec (CommRingCat.of (centralRing K)) :=
  exactSpecMap (originalCompletedCentralChartScalar c (originalSixSurfaceWhole K a) i hi)

theorem publishedCompletedCentralCutChart_local_isPullback (a : Option (Fin 5)) :
    IsPullback (publishedCompletedCentralCutChart_toCompleted K c i hi a)
      (publishedCompletedCentralCutChart_toCentral K c i hi a)
      (publishedCompletedSixIncl K c i hi a ≫ πc) (publishedCompletedCentralBaseMap K c) := by
  rw [publishedCompletedSixIncl_reads_contraction]
  exact originalCompletedCentralChart_isPullback c (originalSixSurfaceWhole K a) i hi

def publishedCompletedCentralCutData : ChartData (publishedCompletedSixCover K c i hi) πc (publishedCompletedCentralBaseMap K c) where
  chart := publishedCompletedCentralCutChart K c i hi
  old := publishedCompletedCentralCutChart_toCompleted K c i hi
  scalar := publishedCompletedCentralCutChart_toCentral K c i hi
  localCartesian := publishedCompletedCentralCutChart_local_isPullback K c i hi

local notation "D₀" => publishedCompletedCentralCutData K c i hi

abbrev publishedCompletedCentralSurface : Scheme.{u} := nativeBaseChanged D₀

abbrev publishedCompletedCentralSurface_toGraph : publishedCompletedCentralSurface K c i hi ⟶
    publishedIndependentCompleted K c i hi := nativeBaseChangeToOld D₀

abbrev publishedCompletedCentralSurface_toCentral : publishedCompletedCentralSurface K c i hi ⟶
    Spec (CommRingCat.of (centralRing K)) := nativeBaseChangeToBase D₀

theorem publishedCompletedCentralSurface_isPullback :
    IsPullback (publishedCompletedCentralSurface_toGraph K c i hi) (publishedCompletedCentralSurface_toCentral K c i hi)
      πc (publishedCompletedCentralBaseMap K c) := nativeBaseChange_isPullback D₀

def publishedCompletedCentralCutChartIncl (a : Option (Fin 5)) :
    publishedCompletedCentralCutChart K c i hi a ⟶ publishedCompletedCentralSurface K c i hi :=
  nativeBaseChangeChartIncl D₀ a

theorem publishedCompletedCentralCutChartIncl_reads_central (a : Option (Fin 5)) :
    publishedCompletedCentralCutChartIncl K c i hi a ≫ publishedCompletedCentralSurface_toCentral K c i hi =
      publishedCompletedCentralCutChart_toCentral K c i hi a :=
  nativeBaseChangeToBase_reads D₀ a

theorem publishedCompletedCentralCutChart_isPullback (a : Option (Fin 5)) :
    IsPullback (publishedCompletedCentralCutChartIncl K c i hi a)
      (publishedCompletedCentralCutChart_toCompleted K c i hi a)
      (publishedCompletedCentralSurface_toGraph K c i hi) (publishedCompletedSixIncl K c i hi a) :=
  nativeBaseChangeChart_actualPullback D₀ a

theorem publishedCompletedCentralCutChart_open (a : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedCentralCutChartIncl K c i hi a) :=
  nativeBaseChangeChartIncl_open D₀ a

theorem publishedCompletedCentralCutChart_cover (x : publishedCompletedCentralSurface K c i hi) :
    ∃ (a : Option (Fin 5)) (y : publishedCompletedCentralCutChart K c i hi a),
      (publishedCompletedCentralCutChartIncl K c i hi a).base y = x :=
  nativeBaseChangeChart_cover D₀ x

def publishedCompletedCentralCutCover : Scheme.OpenCover.{0} (publishedCompletedCentralSurface K c i hi) :=
  nativeBaseChangeOpenCover D₀

#print axioms publishedCompletedCentralSurface_isPullback
#print axioms publishedCompletedCentralCutChart_local_isPullback
#print axioms publishedCompletedCentralCutChartIncl_reads_central
#print axioms publishedCompletedCentralCutChart_isPullback
#print axioms publishedCompletedCentralCutChart_open
#print axioms publishedCompletedCentralCutChart_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCentralCut
