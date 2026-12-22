import HROriginalKMOriginalFirstUOffPrincipal
import HROriginalKMOriginalFirstWireOffUContainment
import HROriginalKMOriginalFirstWireOffOneChart

/-! Whole original first partial resolution over D(A),D(D), not
just the U affine component. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffUGlobal
open HROriginalFirstWire HROriginalWireBase HROriginalFirstVWireSide
open HROriginalFirstUOffPrincipal HROriginalFirstWireOffUContainment HROriginalFirstWireOffOneChart
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

def originalFirstWireOnA :
    Spec (CommRingCat.of (Localization.Away (originalVWireSide K).a)) ⟶ firstWire K :=
  exactSpecMap (originalUOpenARead K) ≫ uIntoWire K

def originalFirstWireOnD :
    Spec (CommRingCat.of (Localization.Away (originalVWireSide K).e)) ⟶ firstWire K :=
  exactSpecMap (originalUOpenDRead K) ≫ uIntoWire K

theorem originalFirstWire_over_A_isPullback :
    IsPullback (originalFirstWireOnA K) (𝟙 _) (toOriginalHypersurface K)
      (exactPrincipalSpec (originalVWireSide K).a) := by
  letI := uIntoWire_open K
  letI := exactPrincipalSpec_open (originalVWireSide K).a
  refine oneChart_fullPrincipalPullback (uIntoWire K) (toOriginalHypersurface K)
    (exactPrincipalSpec (originalVWireSide K).a) (exactSpecMap (originalUOpenARead K)) ?_
    (firstWire_preimage_A_in_u K)
  rw [show uIntoWire K ≫ toOriginalHypersurface K = uProjection K from projection_on_u K]
  exact originalUOpenA_isPullback K

theorem originalFirstWire_over_D_isPullback :
    IsPullback (originalFirstWireOnD K) (𝟙 _) (toOriginalHypersurface K)
      (exactPrincipalSpec (originalVWireSide K).e) := by
  letI := uIntoWire_open K
  letI := exactPrincipalSpec_open (originalVWireSide K).e
  refine oneChart_fullPrincipalPullback (uIntoWire K) (toOriginalHypersurface K)
    (exactPrincipalSpec (originalVWireSide K).e) (exactSpecMap (originalUOpenDRead K)) ?_
    (firstWire_preimage_D_in_u K)
  rw [show uIntoWire K ≫ toOriginalHypersurface K = uProjection K from projection_on_u K]
  exact originalUOpenD_isPullback K

#print axioms originalFirstWire_over_A_isPullback
#print axioms originalFirstWire_over_D_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffUGlobal
