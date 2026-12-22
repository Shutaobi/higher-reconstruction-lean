import D5GeoKMOriginalNativeResidualDenominatorUnion
import D5GeoKMOriginalNativeResidualRefine
import D5GeoKMOriginalPrincipalUnionPushout

/-! Native marked union principal ring is the exact categorical
pushout of the two existing native common-principal refinements. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization OriginalRatioAmbient
open HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

variable (J L : Finset (Fin 4))

theorem originalNativeResidualUnion_isPushout :
    IsPushout (CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r J))
      (CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r L))
      (originalNativeResidualRefine c i r J (J ∪ L) Finset.subset_union_left)
      (originalNativeResidualRefine c i r L (J ∪ L) Finset.subset_union_right) :=
  principalUnion_isPushout (residualNative c i r (pivotSwitchDenominator K r J))
    (residualNative c i r (pivotSwitchDenominator K r L))
    (residualNative c i r (pivotSwitchDenominator K r (J ∪ L)))
    (originalNativeResidualRefine c i r J (J ∪ L) Finset.subset_union_left).hom
    (originalNativeResidualRefine c i r L (J ∪ L) Finset.subset_union_right).hom
    (congrArg (fun q => q.hom) (originalNativeResidualRefine_chart c i r J (J ∪ L) Finset.subset_union_left))
    (congrArg (fun q => q.hom) (originalNativeResidualRefine_chart c i r L (J ∪ L) Finset.subset_union_right))
    (originalNativeResidualDenominator_union_units c i r J L)

#print axioms originalNativeResidualUnion_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
