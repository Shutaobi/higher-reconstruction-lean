import HROriginalKMSixArcToOld
import HROriginalKMRelativeOpenCoverCartesian

/-! The six true first-arc charts are exactly the inverse-image atlas
along the actual descended map to the fixed original six-chart scheme.
Nothing about arbitrary affine fiber products is assumed here. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcInverseAtlas

open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcToOld
open HROriginalSecondSixthGlue HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMRelativeOpenCoverRanges HROriginalKMRelativeOpenCoverCartesian
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t : K)

private theorem originalSixChartOpen_isOpen (a : Option (Fin 5)) : IsOpenImmersion (originalSixChartOpen K a) := by
  cases a with
  | none => exact literalSixChartIncl_open K none
  | some i => exact literalSixChartIncl_open K (some i)

def originalSixArcInverseAtlas :
    Data (Option (Fin 5)) (literalSixChartScheme K) (originalSixArcGlued K t) where
  oldChart a := Spec (originalSixChartRing K a)
  newChart := arcSixChart K t
  oldIncl := originalSixChartOpen K
  newIncl := originalSixArcIncl K t
  oldIncl_open := originalSixChartOpen_isOpen K
  newIncl_open := originalSixArcIncl_open K t
  localMap := originalSixArcChartToOld K t
  globalMap := originalSixArcToOld K t
  mapCommutes := originalSixArcToOld_reads K t
  coversNew := originalSixArcCover K t
  oldPair a b := Spec (originalSixPairRing K a b)
  newPair := arcSixPair K t
  oldFst a b := Spec.map (originalSixPairFstRing K a b)
  oldSnd a b := Spec.map (originalSixPairSndRing K a b)
  newFst := arcSixF K t
  newSnd a b := arcSixT K t a b ≫ arcSixF K t b a
  comparePair := originalSixArcPairToOld K t
  oldCartesian := originalSixPairRing_native_pullback K
  firstPairCartesian := originalSixArcPairToOld_first K t
  newAgrees a b := (originalSixArcPairPullbackInGlued K t a b).w

theorem originalSixArcInverseAtlas_range (a : Option (Fin 5)) :
    Set.range (originalSixArcIncl K t a).base =
      (originalSixArcToOld K t).base ⁻¹' Set.range (originalSixChartOpen K a).base :=
  (originalSixArcInverseAtlas K t).inverseRange a

theorem originalSixArcInverseAtlas_isPullback (a : Option (Fin 5)) :
    IsPullback (originalSixArcIncl K t a) (originalSixArcChartToOld K t a)
      (originalSixArcToOld K t) (originalSixChartOpen K a) :=
  inverseCoverCartesian (originalSixArcInverseAtlas K t) a

#print axioms originalSixArcInverseAtlas_range
#print axioms originalSixArcInverseAtlas_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcInverseAtlas
