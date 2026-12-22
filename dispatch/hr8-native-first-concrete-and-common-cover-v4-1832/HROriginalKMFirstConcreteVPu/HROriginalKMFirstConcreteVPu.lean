import HROriginalKMFirstRefinedOverlap
import D5GeoKMUniversalFirstFullWireMarkedOpen

/-!
# The actual affine common open of the v and sixth-base charts

Start from the actual full first v-reciprocal chart and invert the actual
marked Pv in it. The checked reciprocal identity of the marked principal
opens identifies this concrete spectrum with the true scheme pullback
from the v/Pu refinement, retaining both maps to the original first model.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HROriginalFirstWire

universe u

noncomputable section

variable (K : Type u) [Field K]

attribute [local instance] uLeg_open vLeg_open

def pvInFullV : FullFirstVReciprocal K :=
  fullFirstVRawRead K (MvPolynomial.C (firstVParamProduct K))

abbrev ConcreteVPu := Localization.Away (pvInFullV K)

def pvOpenInFullV :
    Spec (.of (ConcreteVPu K)) ⟶ Spec (.of (FullFirstVReciprocal K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K)))

private instance : IsOpenImmersion (pvOpenInFullV K) :=
  IsOpenImmersion.of_isLocalization (S := ConcreteVPu K) (pvInFullV K)

private theorem pvOpenInFullV_range :
    Set.range (pvOpenInFullV K).base =
      (↑(PrimeSpectrum.basicOpen (pvInFullV K)) : Set (PrimeSpectrum (FullFirstVReciprocal K))) :=
  PrimeSpectrum.localization_away_comap_range (ConcreteVPu K) (pvInFullV K)

private theorem uPu_read :
    actualFirstUCutEquiv K (firstUProductCutRead K (MvPolynomial.C (oldUPu K))) =
      oldUCoeff K (oldUPu K) := by
  change firstUProductCutToChart K (firstUProductCutRead K (MvPolynomial.C (oldUPu K))) = _
  rw [firstUProductCutToChart_read, firstURawToChart_C]

private theorem puIntoUCut_actual_range :
    Set.range (puIntoUCut K).base =
      (↑(PrimeSpectrum.basicOpen (firstUProductCutRead K (MvPolynomial.C (oldUPu K)))) :
        Set (PrimeSpectrum (FirstUProductCut K))) := by
  ext x
  let z : PrimeSpectrum (OldUChart K) := (uCutIso K).inv.base x
  have hz : (uCutIso K).hom.base z = x := by
    change (uCutIso K).hom.base ((uCutIso K).inv.base x) = x
    rw [← Scheme.comp_base_apply, Iso.inv_hom_id]
    rfl
  have hL : x ∈ Set.range (puIntoUCut K).base ↔ z ∈ Set.range (puIntoOldU K).base := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, (uCutIso K).hom.isOpenEmbedding.injective ?_⟩
      rw [hz]
      simpa only [puIntoUCut, Scheme.comp_base_apply] using hy
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [puIntoUCut, Scheme.comp_base_apply, hy]
      exact hz
  have hR : x ∈ PrimeSpectrum.basicOpen (firstUProductCutRead K (MvPolynomial.C (oldUPu K))) ↔
      z ∈ PrimeSpectrum.basicOpen (oldUCoeff K (oldUPu K)) := by
    rw [← hz]
    change actualFirstUCutEquiv K (firstUProductCutRead K (MvPolynomial.C (oldUPu K))) ∉ z.asIdeal ↔
      oldUCoeff K (oldUPu K) ∉ z.asIdeal
    rw [uPu_read]
  have hr : Set.range (puIntoOldU K).base =
      (↑(PrimeSpectrum.basicOpen (oldUCoeff K (oldUPu K))) : Set (PrimeSpectrum (OldUChart K))) :=
    PrimeSpectrum.localization_away_comap_range (OldUPrincipal K) (oldUCoeff K (oldUPu K))
  have hM : z ∈ Set.range (puIntoOldU K).base ↔ z ∈ PrimeSpectrum.basicOpen (oldUCoeff K (oldUPu K)) := by
    rw [hr]
    rfl
  exact hL.trans (hM.trans hR.symm)

theorem actual_Pu_preimage_on_fullV :
    Set.range (pvOpenInFullV K).base = (uLeg K).base ⁻¹' Set.range (puIntoUCut K).base := by
  rw [pvOpenInFullV_range, puIntoUCut_actual_range]
  ext x
  change pvInFullV K ∉ x.asIdeal ↔
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.C (oldUPu K))) ∉ x.asIdeal
  have h := congrArg
    (fun U : TopologicalSpace.Opens (PrimeSpectrum (FullFirstVReciprocal K)) => x ∈ U)
    (actualFirstFullWireOverlapEquiv_Pu_basicOpen K)
  exact ⟨Eq.mp h.symm, Eq.mp h⟩

def concreteVPuIso : Spec (.of (ConcreteVPu K)) ≅ commonVPu K :=
  IsOpenImmersion.isoOfRangeEq (pvOpenInFullV K) (pullback.fst (uLeg K) (puIntoUCut K)) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact actual_Pu_preimage_on_fullV K)

theorem concreteVPu_to_fullV :
    (concreteVPuIso K).hom ≫ pullback.fst (uLeg K) (puIntoUCut K) = pvOpenInFullV K :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem concreteVPu_to_original_v :
    (concreteVPuIso K).hom ≫ commonVPuToV K = pvOpenInFullV K ≫ vLeg K := by
  change (concreteVPuIso K).hom ≫ pullback.fst (uLeg K) (puIntoUCut K) ≫ vLeg K = _
  rw [← Category.assoc, concreteVPu_to_fullV]

theorem concreteVPu_to_original_u :
    (concreteVPuIso K).hom ≫ commonVPuToPu K ≫ puIntoUCut K = pvOpenInFullV K ≫ uLeg K := by
  change (concreteVPuIso K).hom ≫ pullback.snd (uLeg K) (puIntoUCut K) ≫ puIntoUCut K = _
  rw [← pullback.condition, ← Category.assoc, concreteVPu_to_fullV]

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

#print axioms actual_Pu_preimage_on_fullV
#print axioms concreteVPuIso
#print axioms concreteVPu_to_fullV
#print axioms concreteVPu_to_original_v
#print axioms concreteVPu_to_original_u
