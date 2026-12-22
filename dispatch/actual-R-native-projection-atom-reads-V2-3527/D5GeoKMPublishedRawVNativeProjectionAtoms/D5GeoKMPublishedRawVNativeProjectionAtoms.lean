import D5GeoKMPublishedRawVNativeProjection
import HROriginalKMOriginalCompletedRelativeChartPushout

/-! The independent native small-ambient projection agrees with the
original closed graph embedding on the old coordinates and on the
entire completed coefficient base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstVWireSide
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawVProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeProjectionVAtomsRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionVAtomsSmallAmbient : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance nativeProjectionVAtomsDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawVGraphNativeProjectionAtomsRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawVProductCompletedClosed
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedRelativeChartPushout

theorem publishedRawVNativeProjection_compare_C (a : OldVChart K) :
    publishedRawVNativeProjection c i f ((publishedVCompletedAmbientIso c i).hom.hom
      (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i.1 i.2 (MvPolynomial.C a))) =
      publishedRawVCompletedProjection K c i.1 i.2 f (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i.1 i.2 (MvPolynomial.C a)) := by
  have h₀ := publishedVCompletedAmbientIso_constant c i a
  have h₁ := congrArg (fun g : CommRingCat.of (OldVChart K) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2) => g.hom a)
    (publishedRawVGraphNativeCoeff_old c i f)
  have h₂ := originalCompletedChartMap_reads_original c (publishedRawVProductScalar K) (publishedRawFrameWireScalar K (true, f))
      (originalVFirstWireProduct_closedProjection K f) (publishedRawVProductProjection_readsWire K f) i.1 i.2
      (MvPolynomial.C a)
  exact (congrArg (publishedRawVNativeProjection c i f) h₀).trans
    ((publishedRawVNativeProjection_coeff c i f _).trans (h₁.trans h₂.symm))

theorem publishedRawVNativeProjection_compare_X (j : Fin 4) :
    publishedRawVNativeProjection c i f ((publishedVCompletedAmbientIso c i).hom.hom
      (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i.1 i.2 (MvPolynomial.X j))) =
      publishedRawVCompletedProjection K c i.1 i.2 f (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i.1 i.2 (MvPolynomial.X j)) :=
  (congrArg (publishedRawVNativeProjection c i f) (publishedVCompletedAmbientIso_slot c i j)).trans
    ((publishedRawVNativeProjection_slot c i f j).trans
      (originalCompletedChartMap_reads_original c (publishedRawVProductScalar K)
        (publishedRawFrameWireScalar K (true, f)) (originalVFirstWireProduct_closedProjection K f)
        (publishedRawVProductProjection_readsWire K f) i.1 i.2 (MvPolynomial.X j)).symm)

theorem publishedRawVNativeProjection_compare_base (a : Local.BaseRing c) :
    publishedRawVNativeProjection c i f ((publishedVCompletedAmbientIso c i).hom.hom
      (completedTargetToSecondArcTensor c (publishedRawVProductScalar K) i.1 i.2 a)) =
      publishedRawVCompletedProjection K c i.1 i.2 f (completedTargetToSecondArcTensor c (publishedRawVProductScalar K) i.1 i.2 a) := by
  have h₀ := congrArg (fun g : CommRingCat.of (Local.BaseRing c) ⟶ CommRingCat.of (PublishedVCompletedAmbient c i) => g.hom a)
    (publishedVCompletedAmbientIso_completed c i)
  have h₁ := congrArg (fun g : CommRingCat.of (Local.BaseRing c) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2) => g.hom a)
    (publishedRawVGraphNativeCoeff_base c i f)
  have h₂ := originalChart_secondArcMap_reads_completed_target c (publishedRawVProductScalar K) (publishedRawFrameWireScalar K (true, f))
      (originalVFirstWireProduct_closedProjection K f) (publishedRawVProductProjection_readsWire K f) i.1 i.2 a
  exact (congrArg (publishedRawVNativeProjection c i f) h₀).trans
    ((publishedRawVNativeProjection_coeff c i f (vChartScalar c i a)).trans (h₁.trans h₂.symm))

#print axioms publishedRawVNativeProjection_compare_C
#print axioms publishedRawVNativeProjection_compare_X
#print axioms publishedRawVNativeProjection_compare_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
