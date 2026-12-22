import D5ActualKMSpinPlusWallOriginWireClosedScalar
import D5ActualKMSpinPlusWallCartanOriginLegs
import D5ActualKMSpinPlusWallUSixthWirePoint

/-! The entire actual positive origin affine, after its literal
denominator becomes one, retains u and the same contracted point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondChartOriginalSurface HROriginalKMClosedWireOrigin
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallOriginUSixthRead : OldUPrincipal K →+* Polynomial K :=
  (actualKMSpinPlusWallOriginUOpenRead K).comp (actualKMSpinPlusWallOriginalUSixthRead K)

theorem actualKMSpinPlusWallOriginUSixthRead_u :
    actualKMSpinPlusWallOriginUSixthRead K (oldUBaseToPu K (oldUV K)) = Polynomial.X := by
  change actualKMSpinPlusWallOriginUOpenRead K
    (actualKMSpinPlusWallOriginalUSixthRead K (oldUBaseToPu K (oldUV K))) = _
  rw [actualKMSpinPlusWallOriginalUSixthRead_base]
  change actualKMSpinPlusWallOriginUOpenRead K (algebraMap _ _
    (actualKMSpinPlusWallUSixthBaseRead K (oldUV K))) = _
  rw [actualKMSpinPlusWallOriginUOpenRead_base, actualKMSpinPlusWallUSixthBaseRead_u, Polynomial.map_X]

theorem actualKMSpinPlusWallOriginUSixthWire (c i : K) (hi : i^2 = -1) :
    (actualKMSpinPlusWallOriginUSixthRead K).comp (originalSixthSurfaceScalar K) =
      Polynomial.C.comp (originalWireClosedScalar K c i hi) := by
  apply RingHom.ext
  intro z
  have hz := RingHom.congr_fun (actualKMSpinPlusWallOriginalUSixthWirePoint K) z
  change actualKMSpinPlusWallOriginalUSixthRead K (originalSixthSurfaceScalar K z) =
    actualKMSpinPlusWallUConstantMap K (actualKMSpinPlusWallWirePointRead K z) at hz
  change actualKMSpinPlusWallOriginUOpenRead K
    (actualKMSpinPlusWallOriginalUSixthRead K (originalSixthSurfaceScalar K z)) = _
  rw [hz]
  change actualKMSpinPlusWallOriginUOpenRead K (algebraMap _ _
    (Polynomial.C (actualKMSpinPlusWallWirePointRead K z))) =
    Polynomial.C (originalWireClosedScalar K c i hi z)
  rw [actualKMSpinPlusWallOriginUOpenRead_base,Polynomial.map_C]
  exact congrArg Polynomial.C (RingHom.congr_fun (actualKMSpinPlusWallOriginWirePoint_closedScalar K c i hi) z)

#print axioms actualKMSpinPlusWallOriginUSixthRead_u
#print axioms actualKMSpinPlusWallOriginUSixthWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
