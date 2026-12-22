import HROriginalKMOldGenericFibreIso
import HROriginalKMOldGenericFibreGammaRead

/-! Read the actual old structure Γ map on the just-constructed
generic fibre of that same independent old projection. Only the
literal Wire domain input is used; no properness conclusion or
Γ surjectivity is inserted. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HigherReconstruction.D5ActualAffine
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] [hW : IsDomain (HROriginalWireBase.Surface K)]

theorem originalOldWireGamma_generic_read (a : HROriginalWireBase.Surface K) :
    (originalOldWireGenericLift K).appTop.hom
      (nativeActualContractionGammaHom (independentOldRawWireProjection K) a) =
      (Scheme.ΓSpecIso (CommRingCat.of (OriginalOldWireFunctionField K))).inv.hom
        (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K) a) :=
  originalOldWireGamma_faithful_read K
    (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))
    (IsFractionRing.injective (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K)) a

include hW in
theorem originalOldWireGamma_injective :
    Function.Injective (nativeActualContractionGammaHom (independentOldRawWireProjection K)) :=
  originalOldWireGamma_injective_of_faithful K
    (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))
    (IsFractionRing.injective (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K))

#print axioms originalOldWireGamma_generic_read
#print axioms originalOldWireGamma_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
