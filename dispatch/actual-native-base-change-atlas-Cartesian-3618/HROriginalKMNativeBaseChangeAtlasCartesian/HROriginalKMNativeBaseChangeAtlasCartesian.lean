import HROriginalKMNativeBaseChangeAtlasMaps
import HROriginalKMRelativeOpenCoverRanges
import HROriginalKMBaseChangeOpenDescent

/-! The glued scheme is the actual pullback, since the exact chart
intersection squares imply the old chart preimages and the verified
all-test-scheme open descent proves the global universal property. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u
variable {X S A : Scheme.{u}} {C : Scheme.OpenCover.{0} X} {p : X ⟶ S} {q : A ⟶ S}
variable (D : ChartData C p q)

def nativeBaseChangeInverseData :
    HROriginalKMRelativeOpenCoverRanges.Data (ULift.{u} C.I₀) X (nativeBaseChanged D) where
  oldChart := fun a => C.X a.down
  newChart := fun a => D.chart a.down
  oldIncl := fun a => C.f a.down
  newIncl := fun a => nativeBaseChangeChartIncl D a.down
  oldIncl_open := fun _ => inferInstance
  newIncl_open := fun a => nativeBaseChangeChartIncl_open D a.down
  localMap := fun a => D.old a.down
  globalMap := nativeBaseChangeToOld D
  mapCommutes := fun a => nativeBaseChangeToOld_reads D a.down
  coversNew := by
    intro x
    obtain ⟨a, y, hy⟩ := nativeBaseChangeChart_cover D x
    exact ⟨⟨a⟩, y, hy⟩
  oldPair := fun a b => oldPair (C := C) a.down b.down
  newPair := fun a b => newPair D a.down b.down
  oldFst := fun a b => oldPairLeft (C := C) a.down b.down
  oldSnd := fun a b => oldPairRight (C := C) a.down b.down
  newFst := fun a b => newPairLeft D a.down b.down
  newSnd := fun a b => newPairRight D a.down b.down
  comparePair := fun a b => newPairToOld D a.down b.down
  oldCartesian := fun _ _ => IsPullback.of_hasPullback _ _
  firstPairCartesian := fun a b => newPairLeft_cartesian D a.down b.down
  newAgrees := fun a b => (newPair_in_baseChanged D a.down b.down).w

theorem nativeBaseChangeChart_inverseRange (a : C.I₀) :
    Set.range (nativeBaseChangeChartIncl D a).base =
      (nativeBaseChangeToOld D).base ⁻¹' Set.range (C.f a).base :=
  (nativeBaseChangeInverseData D).inverseRange ⟨a⟩

theorem nativeBaseChangeChart_actualPullback (a : C.I₀) :
    IsPullback (nativeBaseChangeChartIncl D a) (D.old a) (nativeBaseChangeToOld D) (C.f a) :=
  nativePullback_from_preimage (nativeBaseChangeToOld_reads D a) (nativeBaseChangeChart_inverseRange D a)

def nativeBaseChangeDescentData :
    HROriginalKMBaseChangeOpenDescent.Data C p q (nativeBaseChangeToOld D) (nativeBaseChangeToBase D) where
  square := nativeBaseChangeSquare D
  chart := D.chart
  inc := nativeBaseChangeChartIncl D
  toOld := D.old
  restricted := nativeBaseChangeChart_actualPullback D
  localPB := by
    intro a
    rw [nativeBaseChangeToBase_reads]
    exact D.localCartesian a

theorem nativeBaseChange_isPullback :
    IsPullback (nativeBaseChangeToOld D) (nativeBaseChangeToBase D) p q :=
  HROriginalKMBaseChangeOpenDescent.global_isPullback (nativeBaseChangeDescentData D)

#print axioms nativeBaseChangeChart_inverseRange
#print axioms nativeBaseChangeChart_actualPullback
#print axioms nativeBaseChange_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
