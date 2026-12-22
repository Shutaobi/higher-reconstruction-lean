import D5GeoKMUniversalOriginalWholeRawUSixthPu
import HROriginalKMRawOriginalBaseOverlap
import HROriginalKMSecondChartOriginalSurfaceRing

/-! The power-series-free raw Pu frame entrance reads every original
raw scalar using the same canonical quotient Wire scale as the five
printed marked ratios. This is the base comparison of the two ambient
maps, valid for every original u-frame. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMRawOriginalBaseOverlap
open HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalWholeRawUSixthPuRead_publishedBase (f : Fin 4 → Bool) (p : HROriginalWireBase.Raw K) :
    originalWholeRawUSixthPuRead K f
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (originalRawAmbientBaseRead K p)) =
    algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
      (originalSixthSurfaceScalar K (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) p)) := by
  let L := SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)
  let F : OldUChart K →+* L := (algebraMap (OldUPrincipal K) L).comp (oldUPrincipalRead K)
  calc
    _ = F (firstURawToChart K (HROriginalWireBase.rawInAmbient K p)) :=
      originalWholeRawUSixthPuRead_C K f (HROriginalWireBase.rawInAmbient K p)
    _ = F (firstUProductCutToChart K (firstUProductCutRead K (HROriginalWireBase.rawInAmbient K p))) :=
      congrArg F (firstUProductCutToChart_read K (HROriginalWireBase.rawInAmbient K p)).symm
    _ = _ := rfl

#print axioms originalWholeRawUSixthPuRead_publishedBase

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
