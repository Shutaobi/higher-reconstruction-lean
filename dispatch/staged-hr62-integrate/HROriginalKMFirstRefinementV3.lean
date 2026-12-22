import HROriginalKMFirstWireGlue
import D5GeoKMUniversalFirstActualUCutEquiv
import D5GeoKMUniversalOldUReciprocalSixthCover

/-!
# The v chart and the literal u-principal sixth-chart base cover the first wire scheme

The original u chart is covered by D(V) and D(Pu). The first of these
really is the full original reciprocal common open in the first scheme,
not another open in a differently glued chart; hence it is already in the
v image. The second remains a specified actual Spec-open of the u chart.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HROriginalFirstWire

universe u

noncomputable section

variable (K : Type u) [Field K]

attribute [local instance] uLeg_open vLeg_open

def uCutIso : Spec (.of (OldUChart K)) ≅ Spec (.of (FirstUProductCut K)) where
  hom := Spec.map (actualFirstUCutEquiv K).toCommRingCatIso.hom
  inv := Spec.map (actualFirstUCutEquiv K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def vIntoWire : Spec (.of (FirstVProductCut K)) ⟶ firstWire K :=
  includeChart (uLeg K) (vLeg K) true

def puIntoOldU : Spec (.of (OldUPrincipal K)) ⟶ Spec (.of (OldUChart K)) :=
  Spec.map (CommRingCat.ofHom (oldUPrincipalRead K))

def puIntoWire : Spec (.of (OldUPrincipal K)) ⟶ firstWire K :=
  (puIntoOldU K ≫ (uCutIso K).hom) ≫ includeChart (uLeg K) (vLeg K) false

private def vIntoU : Spec (.of (FullFirstUReciprocal K)) ⟶ Spec (.of (FirstUProductCut K)) :=
  Spec.map (CommRingCat.ofHom (fullFirstURead K))

private theorem puIntoOldU_range :
    Set.range (puIntoOldU K).base =
      (↑(PrimeSpectrum.basicOpen (oldUCoeff K (oldUPu K))) : Set (PrimeSpectrum (OldUChart K))) :=
  PrimeSpectrum.localization_away_comap_range (OldUPrincipal K) (oldUCoeff K (oldUPu K))

private theorem vIntoU_range :
    Set.range (vIntoU K).base =
      (↑(PrimeSpectrum.basicOpen (fullFirstURatio K)) : Set (PrimeSpectrum (FirstUProductCut K))) :=
  PrimeSpectrum.localization_away_comap_range (FullFirstUReciprocal K) (fullFirstURatio K)

private theorem originalRatio_read :
    actualFirstUCutEquiv K (fullFirstURatio K) = oldUCoeff K (oldUV K) := by
  change firstUProductCutToChart K (firstUProductCutRead K (MvPolynomial.C (oldUV K))) = _
  rw [firstUProductCutToChart_read, firstURawToChart_C]

theorem vIntoWire_open : IsOpenImmersion (vIntoWire K) :=
  includeChart_open _ _ true

theorem puIntoWire_open : IsOpenImmersion (puIntoWire K) := by
  letI : IsOpenImmersion (puIntoOldU K) :=
    IsOpenImmersion.of_isLocalization (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))
  letI := includeChart_open (uLeg K) (vLeg K) false
  unfold puIntoWire
  infer_instance

theorem original_v_pu_cover (x : firstWire K) :
    (∃ y, (vIntoWire K).base y = x) ∨ (∃ y, (puIntoWire K).base y = x) := by
  obtain ⟨b, y, hy⟩ := original_first_cover K x
  cases b with
  | true => exact Or.inl ⟨y, hy⟩
  | false =>
    let z : PrimeSpectrum (OldUChart K) := (uCutIso K).inv.base y
    have hz : (uCutIso K).hom.base z = y := by
      change (uCutIso K).hom.base ((uCutIso K).inv.base y) = y
      rw [← Scheme.comp_base_apply, Iso.inv_hom_id]
      rfl
    have hzOpen : z ∈ PrimeSpectrum.basicOpen ((RingHom.id _) (oldUCoeff K (oldUV K))) ⊔
        PrimeSpectrum.basicOpen ((RingHom.id _) (oldUCoeff K (oldUPu K))) := by
      rw [oldU_original_V_Pu_cover K (RingHom.id _)]
      trivial
    change oldUCoeff K (oldUV K) ∉ z.asIdeal ∨ oldUCoeff K (oldUPu K) ∉ z.asIdeal at hzOpen
    rcases hzOpen with hV | hPu
    · have hRight : y ∈ Set.range (vIntoU K).base := by
        rw [vIntoU_range, ← hz]
        change actualFirstUCutEquiv K (fullFirstURatio K) ∉ z.asIdeal
        rwa [originalRatio_read]
      obtain ⟨w, hw⟩ := hRight
      let q : PrimeSpectrum (FullFirstVReciprocal K) := (commonIso K).inv.base w
      have hq : (commonIso K).hom.base q = w := by
        change (commonIso K).hom.base ((commonIso K).inv.base w) = w
        rw [← Scheme.comp_base_apply, Iso.inv_hom_id]
        rfl
      have hqy : (uLeg K).base q = y := by
        rw [uLeg, Scheme.comp_base_apply, hq]
        exact hw
      refine Or.inl ⟨(vLeg K).base q, ?_⟩
      change (includeChart (uLeg K) (vLeg K) true).base ((vLeg K).base q) = x
      rw [← Scheme.comp_base_apply]
      change (leg (uLeg K) (vLeg K) true ≫ includeChart (uLeg K) (vLeg K) true).base q = x
      rw [common_chart_agrees, ← common_chart_agrees (uLeg K) (vLeg K) false]
      change (uLeg K ≫ includeChart (uLeg K) (vLeg K) false).base q = x
      rw [Scheme.comp_base_apply, hqy]
      exact hy
    · have hRight : z ∈ Set.range (puIntoOldU K).base := by
        rw [puIntoOldU_range]
        exact hPu
      obtain ⟨w, hw⟩ := hRight
      refine Or.inr ⟨w, ?_⟩
      rw [puIntoWire, Scheme.comp_base_apply, Scheme.comp_base_apply, hw, hz]
      exact hy

def vPuCover : Scheme.OpenCover (firstWire K) :=
  Scheme.Cover.mkOfCovers Bool
    (fun b => match b with
      | false => Spec (.of (FirstVProductCut K))
      | true => Spec (.of (OldUPrincipal K)))
    (fun b => match b with
      | false => vIntoWire K
      | true => puIntoWire K)
    (by
      intro x
      rcases original_v_pu_cover K x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, hy⟩)
    (by
      intro b
      cases b
      · exact vIntoWire_open K
      · exact puIntoWire_open K)

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

#print axioms vIntoWire_open
#print axioms puIntoWire_open
#print axioms original_v_pu_cover
#print axioms vPuCover
