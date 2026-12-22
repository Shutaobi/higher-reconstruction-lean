import D5ActualOriginalOldIntegralGammaCover
import D5ActualOriginalOldGenericLiftMeetsOpen
import D5ActualOriginalOldGenericGammaRead
import HigherReconstruction.HR67SameFGenericCoverInjectiveFromDenseOpen

/-! Faithful restriction of the *old global structure sections* to
the canonical old fraction point. The 32 integral affine opens
are the literal old opens, and sheaf separation is on their actual
structure restrictions. No surjectivity or higher RΓ statement. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HigherReconstruction.D5ActualAffine HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualOriginalOldGenericAppTop_injective :
    letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
    Function.Injective (originalOldWireGenericLift K).appTop.hom := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  let R : CommRingCat.{u} := CommRingCat.of (HROriginalWireBase.Surface K)
  letI : IsDomain R := HROriginalWireBase.originalOldWire_isDomain K
  let η : Spec (NativeSameFFractionRing R) ⟶ independentOldRawScheme K :=
    originalOldWireGenericLift K
  have meet : ∀ B : (independentOldRawScheme K).Opens, Set.Nonempty B.1 → Set.range η.base ⊆ B.1 :=
    actualOriginalOldWireGenericLift_range_in_open K
  intro s t h
  refine nativeActualModuleSections_eq_of_restrictions (nativeStructureModule (independentOldRawScheme K))
    (actualOriginalOldAffineGammaOpen K) ⊤ (fun _ => le_top)
    (le_of_eq (actualOriginalOldAffineGammaOpen_iSup K).symm) s t ?_
  intro a
  letI : IsDomain (actualOriginalOldAffineGammaChart K a) := actualOriginalOldAffineGammaChart_domain K a
  apply nativeSameFAffineOpenAppTop_detects_actualRestriction
    (actualOriginalOldAffineGammaOpen K a) (actualOriginalOldAffineGammaOpenIso K a)
  rw [actualOriginalOldAffineGammaOpenIso_reads]
  exact nativeSameFGenericChartAppTop_eq_of_read_eq η meet (independentOldRawChartIncl K a) h

theorem actualOriginalOldGenericGammaRead_injective :
    Function.Injective (actualOriginalOldGenericGammaRead K) := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  let F := CommRingCat.of (OriginalOldWireFunctionField K)
  let e := (Scheme.ΓSpecIso F).commRingCatIsoToRingEquiv
  intro s t h
  apply actualOriginalOldGenericAppTop_injective K
  change e ((originalOldWireGenericLift K).appTop.hom s) =
    e ((originalOldWireGenericLift K).appTop.hom t) at h
  exact e.injective h

#print axioms actualOriginalOldGenericAppTop_injective
#print axioms actualOriginalOldGenericGammaRead_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
