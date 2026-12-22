import HROriginalKMRawAllNativeGlue
import HROriginalKMSixCompletedOverWire

/-! The precise original raw 32-chart cover on the actual arc
and completed contraction. Each chart is the pullback of the same
before-wire raw graph quotient over the already checked original
Surface morphism. The conclusion uses the actual completed target
from the manuscript, not the Cartan/disk in place of that target. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMActualRawFamilyCover

open GenericDoubleRoot Weyl Singular
open HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue HROriginalKMNamedSixFaithfulTarget
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcContraction HROriginalKMSixArcWireCartesian
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMSixCompletedOverWire HROriginalKMOriginalWireArcEquation HROriginalKMPrincipalRingScheme
open HROriginalSecondSixthGlue HROriginalFirstWire
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

abbrev actualRawArcCover : (originalSixArcGlued K t).OpenCover.{0} :=
  (actualRawFramesCoverSix K).pullback₁ (originalSixArcToOld K t)

abbrev actualRawCompletedCover : (originalSixCompletedGlued K t i hi).OpenCover.{0} :=
  (actualRawFramesCoverSix K).pullback₁ (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t)

theorem actualRawArcChart_native_inverse (a : Bool × (Fin 4 → Bool)) :
    IsPullback ((actualRawArcCover K t).f a)
      ((actualRawFramesCoverSix K).pullbackHom (originalSixArcToOld K t) a)
      (originalSixArcToOld K t) (actualRawFrameIntoSix K a.1 a.2) :=
  IsPullback.of_hasPullback (originalSixArcToOld K t) (actualRawFrameIntoSix K a.1 a.2)

theorem actualRawCompletedChart_native_inverse (a : Bool × (Fin 4 → Bool)) :
    IsPullback ((actualRawCompletedCover K t i hi).f a)
      ((actualRawFramesCoverSix K).pullbackHom
        (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t) a)
      (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t)
      (actualRawFrameIntoSix K a.1 a.2) :=
  IsPullback.of_hasPullback (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t)
    (actualRawFrameIntoSix K a.1 a.2)

theorem actualRawArcChart_cartesian_over_surface (a : Bool × (Fin 4 → Bool)) :
    IsPullback ((actualRawFramesCoverSix K).pullbackHom (originalSixArcToOld K t) a)
      ((actualRawArcCover K t).f a ≫ originalSixArcContraction K t i hi)
      (exactSpecMap (originalWholeRawGraphSurfaceRead K a.1 a.2))
      (exactSpecMap (wireToAffineArc t i hi)) := by
  have h := (actualRawArcChart_native_inverse K t a).flip.paste_vert
    (originalSixArc_global_cartesian_over_wire K t i hi)
  change IsPullback ((actualRawFramesCoverSix K).pullbackHom (originalSixArcToOld K t) a)
    ((actualRawArcCover K t).f a ≫ originalSixArcContraction K t i hi)
    (actualRawFrameIntoSix K a.1 a.2 ≫ originalSixWireProjection K)
    (exactSpecMap (wireToAffineArc t i hi)) at h
  rw [actualRawFrameIntoSix_native_surface] at h
  exact h

theorem actualRawCompletedChart_cartesian_over_surface (a : Bool × (Fin 4 → Bool)) :
    IsPullback ((actualRawFramesCoverSix K).pullbackHom
        (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t) a)
      ((actualRawCompletedCover K t i hi).f a ≫ originalSixCompletedContraction K t i hi)
      (exactSpecMap (originalWholeRawGraphSurfaceRead K a.1 a.2))
      (originalSixCompletedAdicMap K t ≫ exactSpecMap (wireToAffineArc t i hi)) := by
  have h := (actualRawCompletedChart_native_inverse K t i hi a).flip.paste_vert
    (originalSixCompleted_global_cartesian_over_wire K t i hi)
  change IsPullback ((actualRawFramesCoverSix K).pullbackHom
      (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t) a)
    ((actualRawCompletedCover K t i hi).f a ≫ originalSixCompletedContraction K t i hi)
    (actualRawFrameIntoSix K a.1 a.2 ≫ originalSixWireProjection K)
    (originalSixCompletedAdicMap K t ≫ exactSpecMap (wireToAffineArc t i hi)) at h
  rw [actualRawFrameIntoSix_native_surface] at h
  exact h

#print axioms actualRawArcChart_native_inverse
#print axioms actualRawCompletedChart_native_inverse
#print axioms actualRawArcChart_cartesian_over_surface
#print axioms actualRawCompletedChart_cartesian_over_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMActualRawFamilyCover
