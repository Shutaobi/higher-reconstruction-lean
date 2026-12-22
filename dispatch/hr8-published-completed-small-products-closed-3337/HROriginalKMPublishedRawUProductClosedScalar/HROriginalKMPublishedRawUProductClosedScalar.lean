import HROriginalKMPublishedRawFrameCompletedSpec
import HROriginalKMFirstUWireProductGraphClosed
import D5GeoKMOriginalFirstUWireSide

/-! The original U graph closure in the smaller actual first-wire
product has its independently given old wire scalar. Verify the
two maps on the same original raw ring, not only by comparing fibers. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawUProductClosedScalar
open W4Universal UniversalResidual HROriginalWireBase HROriginalFirstUWireSide
open HROriginalPublishedRawFrameCompletedSpec
universe u
variable (K : Type u) [Field K] [CharZero K]
local instance ambientBeforeWire : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance ambientOverWire : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance denseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawCut (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

def publishedRawUProductScalar : HROriginalWireBase.Surface K →+* OriginalWholeUNormalizedAmbient K :=
  MvPolynomial.C.comp ((actualFirstUCutEquiv K).toRingHom.comp (uRead K))

theorem publishedRawUProductProjection_surjective (f : Fin 4 → Bool) :
    Function.Surjective (originalUFirstWireProduct_closedProjection K f) :=
  HROriginalKMFirstUWireProductGraphClosed.originalUProductGraphProjection_surjective K f

theorem publishedRawUProductProjection_readsWire (f : Fin 4 → Bool) :
    (originalUFirstWireProduct_closedProjection K f).comp (publishedRawUProductScalar K) =
      publishedRawFrameWireScalar K (false, f) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change originalUFirstWireProduct_closedProjection K f
    (MvPolynomial.C (actualFirstUCutEquiv K (uRead K (Ideal.Quotient.mk (EquationIdeal K) x)))) = _
  rw [originalUSurface_mk]
  change originalUFirstWireProduct_closedProjection K f
    (MvPolynomial.C (firstUProductCutToChart K (firstUProductCutRead K (rawInAmbient K x)))) = _
  rw [firstUProductCutToChart_read]
  have h : originalWholeUNormalizedMap K (MvPolynomial.C (rawInAmbient K x)) =
      MvPolynomial.C (firstURawToChart K (rawInAmbient K x)) :=
    MvPolynomial.map_C _ _
  rw [← h, originalUFirstWireProduct_closedProjection_read]
  change (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f)) (MvPolynomial.C (rawInAmbient K x)) = _
  rfl

#print axioms publishedRawUProductProjection_surjective
#print axioms publishedRawUProductProjection_readsWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawUProductClosedScalar
