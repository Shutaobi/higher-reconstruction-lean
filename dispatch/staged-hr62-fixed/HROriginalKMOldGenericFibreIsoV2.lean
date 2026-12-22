import HROriginalKMOldGenericFaithfulFieldPullback
import Mathlib.RingTheory.Localization.FractionRing

/-! Generic fibre of the actual independent old projection.
The sole ring-type input is that the literal original Wire ring
is a domain. The fibre certificate is a Scheme pullback over
its own canonical fraction-field map. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalKMIndependentOldRawAtlas HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] [IsDomain (HROriginalWireBase.Surface K)]

abbrev OriginalOldWireFunctionField := FractionRing (HROriginalWireBase.Surface K)

def originalOldWireGenericMap :
    Spec (CommRingCat.of (OriginalOldWireFunctionField K)) ⟶
      Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  exactSpecMap (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))

def originalOldWireGenericLift :
    Spec (CommRingCat.of (OriginalOldWireFunctionField K)) ⟶ independentOldRawScheme K :=
  originalOldWireFaithfulFieldLift K
    (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))
    (IsFractionRing.injective (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))

theorem originalOldWireGeneric_isPullback :
    IsPullback (originalOldWireGenericLift K) (𝟙 _) (independentOldRawWireProjection K)
      (originalOldWireGenericMap K) :=
  originalOldWireFaithfulField_isPullback K
    (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))
    (IsFractionRing.injective (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))

instance originalOldWireGeneric_hasPullback :
    HasPullback (independentOldRawWireProjection K) (originalOldWireGenericMap K) :=
  (originalOldWireGeneric_isPullback K).hasPullback

def originalOldWireGenericFibreIso :
    Spec (CommRingCat.of (OriginalOldWireFunctionField K)) ≅
      pullback (independentOldRawWireProjection K) (originalOldWireGenericMap K) :=
  (originalOldWireGeneric_isPullback K).isoPullback

#print axioms originalOldWireGeneric_isPullback
#print axioms originalOldWireGenericFibreIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
