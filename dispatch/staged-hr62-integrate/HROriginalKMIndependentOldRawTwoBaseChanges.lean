import HROriginalKMIndependentOldRawIsoOverWire
import HROriginalKMSixCompletedOverWire

/-! The actual native arc and adic schemes are base changes of the
separately constructed old graph, over that old graph's independently
glued literal wire contraction. This is transport of actual cartesian
diagrams, not formation of schematic images after base change. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcToOld HROriginalKMSixArcGlued HROriginalKMSixArcContraction HROriginalKMSixArcWireCartesian
open HROriginalKMSixCompletedToArc HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
open HROriginalKMSixCompletedOverWire HROriginalKMSixCompletedCartesian
open HROriginalKMOriginalWireArcEquation HROriginalKMPrincipalRingScheme HROriginalKMNamedSixFaithfulTarget
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem independentOldWireIso_isPullback :
    IsPullback (nativeToIndependentOldRawIso K).hom (originalSixWireProjection K)
      (independentOldRawWireProjection K) (𝟙 (independentOldRawWireTarget K)) := by
  let ε := nativeToIndependentOldRawIso K
  letI : IsIso ε.hom := ⟨⟨ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩⟩
  change IsPullback ε.hom (originalSixWireProjection K)
    (independentOldRawWireProjection K) (𝟙 (independentOldRawWireTarget K))
  apply IsPullback.of_horiz_isIso
  exact ⟨(nativeToIndependentOldRawIso_over_wire K).trans (Category.comp_id _).symm⟩

variable (t i : K) (hi : i ^ 2 = -1)

theorem independentOldRawArc_cartesian :
    IsPullback (originalSixArcToOld K t ≫ (nativeToIndependentOldRawIso K).hom)
      (originalSixArcContraction K t i hi) (independentOldRawWireProjection K)
      (exactSpecMap (wireToAffineArc t i hi)) := by
  have h : IsPullback (originalSixArcToOld K t) (originalSixArcContraction K t i hi)
      (originalSixWireProjection K) (exactSpecMap (wireToAffineArc t i hi)) :=
    originalSixArc_global_cartesian_over_wire K t i hi
  simpa only [Category.comp_id] using h.paste_horiz (independentOldWireIso_isPullback K)

theorem independentOldRawCompleted_cartesian :
    IsPullback (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t ≫ (nativeToIndependentOldRawIso K).hom)
      (originalSixCompletedContraction K t i hi) (independentOldRawWireProjection K)
      (originalSixCompletedAdicMap K t ≫ exactSpecMap (wireToAffineArc t i hi)) := by
  have h : IsPullback (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t)
      (originalSixCompletedContraction K t i hi) (originalSixWireProjection K)
      (originalSixCompletedAdicMap K t ≫ exactSpecMap (wireToAffineArc t i hi)) :=
    originalSixCompleted_global_cartesian_over_wire K t i hi
  simpa only [Category.comp_id, Category.assoc] using h.paste_horiz (independentOldWireIso_isPullback K)

#print axioms independentOldRawArc_cartesian
#print axioms independentOldRawCompleted_cartesian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
