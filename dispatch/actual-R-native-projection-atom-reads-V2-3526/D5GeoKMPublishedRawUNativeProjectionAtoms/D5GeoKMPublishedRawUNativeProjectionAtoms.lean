import D5GeoKMPublishedRawUNativeProjection
import HROriginalKMOriginalCompletedRelativeChartPushout

/-! The independent native small-ambient projection agrees with the
original closed graph embedding on the old coordinates and on the
entire completed coefficient base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawUProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeProjectionUAtomsRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionUAtomsSmallAmbient : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance nativeProjectionUAtomsDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawUGraphNativeProjectionAtomsRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawUProductCompletedClosed
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedRelativeChartPushout

theorem publishedRawUNativeProjection_compare_C (a : OldUChart K) :
    publishedRawUNativeProjection c i f ((publishedUCompletedAmbientIso c i).hom.hom
      (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i.1 i.2 (MvPolynomial.C a))) =
      publishedRawUCompletedProjection K c i.1 i.2 f (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i.1 i.2 (MvPolynomial.C a)) := by
  have h₀ := publishedUCompletedAmbientIso_constant c i a
  have h₁ := congrArg (fun g : CommRingCat.of (OldUChart K) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2) => g.hom a)
    (publishedRawUGraphNativeCoeff_old c i f)
  have h₂ := originalCompletedChartMap_reads_original c (publishedRawUProductScalar K) (publishedRawFrameWireScalar K (false, f))
      (originalUFirstWireProduct_closedProjection K f) (publishedRawUProductProjection_readsWire K f) i.1 i.2
      (MvPolynomial.C a)
  exact (congrArg (publishedRawUNativeProjection c i f) h₀).trans
    ((publishedRawUNativeProjection_coeff c i f _).trans (h₁.trans h₂.symm))

theorem publishedRawUNativeProjection_compare_X (j : Fin 4) :
    publishedRawUNativeProjection c i f ((publishedUCompletedAmbientIso c i).hom.hom
      (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i.1 i.2 (MvPolynomial.X j))) =
      publishedRawUCompletedProjection K c i.1 i.2 f (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i.1 i.2 (MvPolynomial.X j)) :=
  (congrArg (publishedRawUNativeProjection c i f) (publishedUCompletedAmbientIso_slot c i j)).trans
    ((publishedRawUNativeProjection_slot c i f j).trans
      (originalCompletedChartMap_reads_original c (publishedRawUProductScalar K)
        (publishedRawFrameWireScalar K (false, f)) (originalUFirstWireProduct_closedProjection K f)
        (publishedRawUProductProjection_readsWire K f) i.1 i.2 (MvPolynomial.X j)).symm)

theorem publishedRawUNativeProjection_compare_base (a : Local.BaseRing c) :
    publishedRawUNativeProjection c i f ((publishedUCompletedAmbientIso c i).hom.hom
      (completedTargetToSecondArcTensor c (publishedRawUProductScalar K) i.1 i.2 a)) =
      publishedRawUCompletedProjection K c i.1 i.2 f (completedTargetToSecondArcTensor c (publishedRawUProductScalar K) i.1 i.2 a) := by
  have h₀ := congrArg (fun g : CommRingCat.of (Local.BaseRing c) ⟶ CommRingCat.of (PublishedUCompletedAmbient c i) => g.hom a)
    (publishedUCompletedAmbientIso_completed c i)
  have h₁ := congrArg (fun g : CommRingCat.of (Local.BaseRing c) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2) => g.hom a)
    (publishedRawUGraphNativeCoeff_base c i f)
  have h₂ := originalChart_secondArcMap_reads_completed_target c (publishedRawUProductScalar K) (publishedRawFrameWireScalar K (false, f))
      (originalUFirstWireProduct_closedProjection K f) (publishedRawUProductProjection_readsWire K f) i.1 i.2 a
  exact (congrArg (publishedRawUNativeProjection c i f) h₀).trans
    ((publishedRawUNativeProjection_coeff c i f (sideBase (actual c i).rev a)).trans (h₁.trans h₂.symm))

#print axioms publishedRawUNativeProjection_compare_C
#print axioms publishedRawUNativeProjection_compare_X
#print axioms publishedRawUNativeProjection_compare_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
