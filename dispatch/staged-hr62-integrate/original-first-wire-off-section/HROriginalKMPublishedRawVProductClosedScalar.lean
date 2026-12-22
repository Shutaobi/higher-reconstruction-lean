import HROriginalKMPublishedRawFrameCompletedSpec
import D5GeoKMOriginalVFirstWireProductClosureIdeal
import D5GeoKMOriginalFirstVWireSide

/-! The original V graph closure in the smaller actual first-wire
product has its independently given old wire scalar. Verify the
two maps on the same original raw ring, not only by comparing fibers. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawVProductClosedScalar
open W4Universal UniversalResidual HROriginalWireBase HROriginalFirstVWireSide
open HROriginalPublishedRawFrameCompletedSpec
universe u
variable (K : Type u) [Field K] [CharZero K]
local instance ambientBeforeWire : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance ambientOverWire : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance denseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawCut (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

def publishedRawVProductScalar : HROriginalWireBase.Surface K →+* ResidualAmbient K :=
  MvPolynomial.C.comp ((actualFirstVCutEquiv K).toRingHom.comp (vRead K))

theorem publishedRawVProductProjection_surjective (f : Fin 4 → Bool) :
    Function.Surjective (originalVFirstWireProduct_closedProjection K f) :=
  by
    let I := RingHom.ker (actualOriginalVFrameRead K f)
    let e := originalWholeRawVNormalizedEquiv K f
    change Function.Surjective (fun x : ResidualAmbient K => e.symm (Ideal.Quotient.mk I x))
    exact e.symm.surjective.comp Ideal.Quotient.mk_surjective

theorem publishedRawVProductProjection_readsWire (f : Fin 4 → Bool) :
    (originalVFirstWireProduct_closedProjection K f).comp (publishedRawVProductScalar K) =
      publishedRawFrameWireScalar K (true, f) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change originalVFirstWireProduct_closedProjection K f
    (MvPolynomial.C (actualFirstVCutEquiv K (vRead K (Ideal.Quotient.mk (EquationIdeal K) x)))) = _
  rw [originalVSurface_mk]
  change originalVFirstWireProduct_closedProjection K f
    (MvPolynomial.C (firstVProductCutToChart K (firstVProductCutRead K (rawInAmbient K x)))) = _
  rw [firstVProductCutToChart_read]
  have h : firstVWholeRawFrameNormalizedMap K (MvPolynomial.C (rawInAmbient K x)) =
      MvPolynomial.C (firstVRawToOldV K (rawInAmbient K x)) :=
    MvPolynomial.map_C _ _
  rw [← h, originalVFirstWireProduct_closedProjection_read]
  change (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f)) (MvPolynomial.C (rawInAmbient K x)) = _
  rfl

#print axioms publishedRawVProductProjection_surjective
#print axioms publishedRawVProductProjection_readsWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawVProductClosedScalar
