import HROriginalKMOriginalFirstVOffPrincipal
import HROriginalKMOriginalFirstWireOffVContainment
import HROriginalKMOriginalFirstWireOffOneChart

/-! On D(B) and D(C) the original first wire resolution is the
actual affine target open: a genuine native Cartesian square whose
projection to the principal base is the identity. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffVGlobal

open HROriginalFirstWire HROriginalFirstRefinement HROriginalWireBase HROriginalFirstVWireSide
open HROriginalFirstVOffPrincipal HROriginalFirstWireOffVContainment HROriginalFirstWireOffOneChart
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

def originalFirstWireOnB :
    Spec (CommRingCat.of (Localization.Away (originalVWireSide K).b)) ⟶ firstWire K :=
  exactSpecMap (originalVOpenBRead K) ≫ vIntoWire K

def originalFirstWireOnC :
    Spec (CommRingCat.of (Localization.Away (originalVWireSide K).c)) ⟶ firstWire K :=
  exactSpecMap (originalVOpenCRead K) ≫ vIntoWire K

theorem originalFirstWire_over_B_isPullback :
    IsPullback (originalFirstWireOnB K) (𝟙 _) (toOriginalHypersurface K)
      (exactPrincipalSpec (originalVWireSide K).b) := by
  letI : IsOpenImmersion (vIntoWire K) := vIntoWire_open K
  letI := exactPrincipalSpec_open (originalVWireSide K).b
  refine oneChart_fullPrincipalPullback (vIntoWire K) (toOriginalHypersurface K)
    (exactPrincipalSpec (originalVWireSide K).b) (exactSpecMap (originalVOpenBRead K)) ?_
    (firstWire_preimage_B_in_v K)
  rw [show vIntoWire K ≫ toOriginalHypersurface K = vProjection K from projection_on_v K]
  exact originalVOpenB_isPullback K

theorem originalFirstWire_over_C_isPullback :
    IsPullback (originalFirstWireOnC K) (𝟙 _) (toOriginalHypersurface K)
      (exactPrincipalSpec (originalVWireSide K).c) := by
  letI : IsOpenImmersion (vIntoWire K) := vIntoWire_open K
  letI := exactPrincipalSpec_open (originalVWireSide K).c
  refine oneChart_fullPrincipalPullback (vIntoWire K) (toOriginalHypersurface K)
    (exactPrincipalSpec (originalVWireSide K).c) (exactSpecMap (originalVOpenCRead K)) ?_
    (firstWire_preimage_C_in_v K)
  rw [show vIntoWire K ≫ toOriginalHypersurface K = vProjection K from projection_on_v K]
  exact originalVOpenC_isPullback K

#print axioms originalFirstWire_over_B_isPullback
#print axioms originalFirstWire_over_C_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffVGlobal
