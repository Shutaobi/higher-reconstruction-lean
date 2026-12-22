import HROriginalKMFirstCommonURead

/-!
# The same old-u principal map in the actual v/Pu intersection

The known exact normalized old D(U·Pv) ring legs are the projections of
that true first-scheme intersection. The u-side assertion is checked
after the particular Pu open immersion, so equality of the maps to the
ambient cut determines the same Pu map; no chart comparison is assumed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open W4Universal HROriginalFirstWire

universe u

noncomputable section

variable (K : Type u) [Field K]

def oldVDenseUToPu : Spec (.of (OldVDenseU K)) ⟶ Spec (.of (OldUPrincipal K)) :=
  Spec.map (CommRingCat.ofHom ((exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K)))

theorem oldVDenseUToOriginalCommon_reads_u :
    (oldVDenseUToOriginalCommon K).hom ≫ commonVPuToPu K = oldVDenseUToPu K := by
  letI : IsOpenImmersion (puIntoOldU K) :=
    IsOpenImmersion.of_isLocalization (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))
  letI : IsOpenImmersion (puIntoUCut K) :=
    inferInstanceAs (IsOpenImmersion (puIntoOldU K ≫ (uCutIso K).hom))
  rw [← cancel_mono (puIntoUCut K), Category.assoc]
  change ((oldVDenseUToConcrete K).hom ≫ (concreteVPuIso K).hom) ≫
      (commonVPuToPu K ≫ puIntoUCut K) = oldVDenseUToPu K ≫ puIntoUCut K
  rw [Category.assoc, concreteVPu_to_original_u]
  have h :
      ((CommRingCat.ofHom (fullFirstURead K) ≫ (actualFirstFullWireOverlapEquiv K).toCommRingCatIso.hom) ≫
        CommRingCat.ofHom (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K))) ≫
        (concreteToOldVDenseU K).toCommRingCatIso.hom =
      ((actualFirstUCutEquiv K).toCommRingCatIso.hom ≫ CommRingCat.ofHom (oldUPrincipalRead K)) ≫
        CommRingCat.ofHom ((exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact actualCommonCutU_is_original K a
  change (oldVDenseUToConcrete K).hom ≫ pvOpenInFullV K ≫ uLeg K =
    oldVDenseUToPu K ≫ (puIntoOldU K ≫ (uCutIso K).hom)
  simp only [oldVDenseUToConcrete, pvOpenInFullV, uLeg, commonIso, oldVDenseUToPu,
    puIntoOldU, uCutIso, ← Spec.map_comp]
  exact congrArg (fun a => Spec.map a) h

/-- Explicit matching on both recorded base projections of the same
actual first-scheme common open. -/
theorem oldVDenseU_original_both_legs :
    ((oldVDenseUToOriginalCommon K).hom ≫ commonVPuToV K = oldVDenseUToVWire K) ∧
    ((oldVDenseUToOriginalCommon K).hom ≫ commonVPuToPu K = oldVDenseUToPu K) :=
  ⟨oldVDenseUToOriginalCommon_reads_v K, oldVDenseUToOriginalCommon_reads_u K⟩

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

#print axioms oldVDenseUToOriginalCommon_reads_u
#print axioms oldVDenseU_original_both_legs
