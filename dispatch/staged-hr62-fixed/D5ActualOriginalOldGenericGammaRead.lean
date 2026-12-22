import HROriginalKMOldGenericFibreGammaExact
import D5ActualOriginalOldWireDomain

/-! The actual pre-arc Wire injects into the global structure
sections of its own old graph. Their same generic restriction
composes with the contraction map to the canonical fraction-ring
map. No Γ-surjectivity or derived positive vanishing is assumed. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HigherReconstruction.D5ActualAffine HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualOriginalOldGenericGammaRead :
    ((independentOldRawScheme K).presheaf.obj (op ⊤)) →+*
      FractionRing (HROriginalWireBase.Surface K) := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  exact (Scheme.ΓSpecIso (CommRingCat.of (OriginalOldWireFunctionField K))).hom.hom.comp
    (originalOldWireGenericLift K).appTop.hom

theorem actualOriginalOldGenericGammaRead_comp :
    (actualOriginalOldGenericGammaRead K).comp
        (nativeActualContractionGammaHom (independentOldRawWireProjection K)) =
      algebraMap (HROriginalWireBase.Surface K) (FractionRing (HROriginalWireBase.Surface K)) := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  apply RingHom.ext
  intro a
  let F := CommRingCat.of (OriginalOldWireFunctionField K)
  let e := Scheme.ΓSpecIso F
  change e.hom.hom ((originalOldWireGenericLift K).appTop.hom
    (nativeActualContractionGammaHom (independentOldRawWireProjection K) a)) = _
  rw [originalOldWireGamma_generic_read]
  have h := congrArg (fun f : F ⟶ F => f.hom) e.inv_hom_id
  exact DFunLike.congr_fun h (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireFunctionField K) a)

theorem actualOriginalOldWireGamma_injective :
    Function.Injective (nativeActualContractionGammaHom (independentOldRawWireProjection K)) := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  exact originalOldWireGamma_injective K

#print axioms actualOriginalOldGenericGammaRead_comp
#print axioms actualOriginalOldWireGamma_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
