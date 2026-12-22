import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedToOrdinary
import HROriginalKMRelativeOpenCoverRanges
import HROriginalKMNativePullbackRange

/-! The comparison to the original ordinary fibre restricts on every
original affine chart to exactly its literal radical quotient. This
records the actual comparison squares, without assuming a different
global reduction object or a chosen cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

def nativeSameFOriginalReducedClosedFibreGluedInverseData :
    HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges.Data
      (ULift.{u} (Fin (nativeSameFFiniteAffineSize X)))
      (nativeSameFOriginalClosedFibre f) (nativeSameFOriginalReducedClosedFibreGlued f) where
  oldChart := fun a => (nativeSameFOriginalClosedFibreAtlasData f).chart a.down
  newChart := fun a => nativeSameFOriginalReducedClosedFibrePairVertex f a.down
  oldIncl := fun a => nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a.down
  newIncl := fun a => nativeSameFOriginalReducedClosedFibreGluedChartIncl f a.down
  oldIncl_open := fun a => nativeBaseChangeChartIncl_open (nativeSameFOriginalClosedFibreAtlasData f) a.down
  newIncl_open := fun a => nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f a.down
  localMap := fun a => nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a.down
  globalMap := nativeSameFOriginalReducedClosedFibreGluedToOrdinary f
  mapCommutes := fun a => nativeSameFOriginalReducedClosedFibreGluedToOrdinary_reads f a.down
  coversNew := by
    intro x
    obtain ⟨a, y, hy⟩ := nativeSameFOriginalReducedClosedFibreGluedChart_cover f x
    exact ⟨⟨a⟩, y, hy⟩
  oldPair := fun a b => newPair (nativeSameFOriginalClosedFibreAtlasData f) a.down b.down
  newPair := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair f a.down b.down
  oldFst := fun a b => newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a.down b.down
  oldSnd := fun a b => newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a.down b.down
  newFst := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair_left f a.down b.down
  newSnd := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair_right f a.down b.down
  comparePair := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a.down b.down
  oldCartesian := fun a b => newPair_in_baseChanged (nativeSameFOriginalClosedFibreAtlasData f) a.down b.down
  firstPairCartesian := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a.down b.down
  newAgrees := fun a b => (nativeSameFOriginalReducedClosedFibreGlued_pair_isPullback f a.down b.down).w

theorem nativeSameFOriginalReducedClosedFibreGluedChart_inverseRange (a : Fin (nativeSameFFiniteAffineSize X)) :
    Set.range (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a).base =
      (nativeSameFOriginalReducedClosedFibreGluedToOrdinary f).base ⁻¹'
        Set.range (nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a).base :=
  (nativeSameFOriginalReducedClosedFibreGluedInverseData f).inverseRange ⟨a⟩

theorem nativeSameFOriginalReducedClosedFibreGluedChart_isPullback (a : Fin (nativeSameFFiniteAffineSize X)) :
    IsPullback (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a)
      (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a)
      (nativeSameFOriginalReducedClosedFibreGluedToOrdinary f)
      (nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a) := by
  letI : IsOpenImmersion (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a) :=
    nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f a
  exact nativePullback_from_preimage (nativeSameFOriginalReducedClosedFibreGluedToOrdinary_reads f a)
    (nativeSameFOriginalReducedClosedFibreGluedChart_inverseRange f a)

#print axioms nativeSameFOriginalReducedClosedFibreGluedChart_inverseRange
#print axioms nativeSameFOriginalReducedClosedFibreGluedChart_isPullback
end HigherReconstruction.D5ActualAffine
end
