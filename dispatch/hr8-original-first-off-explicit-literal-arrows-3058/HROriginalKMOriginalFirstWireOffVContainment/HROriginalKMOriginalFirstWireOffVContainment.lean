import D5GeoKMOriginalFirstUWireSide
import HROriginalKMFirstRefinement
import HROriginalKMPrincipalRingScheme

/-! In the original first-wire geometry the preimages of D(B) and
D(C) are contained in the actual V chart. A point in the U chart
over either open is forced into the literal reciprocal open D(V);
this uses the true unreduced U chart equations, not a test over
closed points or over a dense chart. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffVContainment

open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalWireBase
open HROriginalFirstWire HROriginalFirstRefinement HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

attribute [local instance] uLeg_open vLeg_open

private theorem uLeg_range_off :
    Set.range (uLeg K).base = (PrimeSpectrum.basicOpen (fullFirstURatio K) :
      Set (PrimeSpectrum (FirstUProductCut K))) := by
  let f := Spec.map (CommRingCat.ofHom (fullFirstURead K))
  have hr : Set.range f.base = (PrimeSpectrum.basicOpen (fullFirstURatio K) :
      Set (PrimeSpectrum (FirstUProductCut K))) :=
    PrimeSpectrum.localization_away_comap_range (FullFirstUReciprocal K) (fullFirstURatio K)
  rw [← hr]
  ext y
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(commonIso K).hom.base w, by simpa only [uLeg, f, Scheme.comp_base_apply] using hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨(commonIso K).inv.base w, ?_⟩
    have he : (commonIso K).hom.base ((commonIso K).inv.base w) = w := by
      rw [← Scheme.comp_base_apply, Iso.inv_hom_id]
      rfl
    rw [uLeg, Scheme.comp_base_apply, he]
    exact hw

private theorem preimage_principal_in_v (q : HROriginalWireBase.Surface K)
    (cut : ∀ y : PrimeSpectrum (FirstUProductCut K), uRead K q ∉ y.asIdeal →
      fullFirstURatio K ∉ y.asIdeal) :
    (toOriginalHypersurface K).base ⁻¹' Set.range (exactPrincipalSpec q).base ⊆ Set.range (vIntoWire K).base := by
  intro x hx
  obtain ⟨b, y, hy⟩ := original_first_cover K x
  cases b with
  | true => exact ⟨y, hy⟩
  | false =>
    have hp : (uProjection K).base y = (toOriginalHypersurface K).base x := by
      calc
        _ = (includeChart (uLeg K) (vLeg K) false ≫ toOriginalHypersurface K).base y :=
          congrArg (fun f => f.base y) (projection_on_u K).symm
        _ = (toOriginalHypersurface K).base ((includeChart (uLeg K) (vLeg K) false).base y) := rfl
        _ = _ := congrArg (fun t : firstWire K => (toOriginalHypersurface K).base t) hy
    have h : (uProjection K).base y ∈ (PrimeSpectrum.basicOpen q : Set (PrimeSpectrum (HROriginalWireBase.Surface K))) := by
      rw [hp, ← exactPrincipalSpec_range q]
      exact hx
    change uRead K q ∉ y.asIdeal at h
    have hu : y ∈ Set.range (uLeg K).base := by
      rw [uLeg_range_off K]
      exact cut y h
    obtain ⟨w, hw⟩ := hu
    refine ⟨(vLeg K).base w, ?_⟩
    change (includeChart (uLeg K) (vLeg K) true).base ((vLeg K).base w) = x
    have e : vLeg K ≫ includeChart (uLeg K) (vLeg K) true =
        uLeg K ≫ includeChart (uLeg K) (vLeg K) false :=
      (common_chart_agrees (uLeg K) (vLeg K) true).trans
        (common_chart_agrees (uLeg K) (vLeg K) false).symm
    calc
      _ = (vLeg K ≫ includeChart (uLeg K) (vLeg K) true).base w := rfl
      _ = (uLeg K ≫ includeChart (uLeg K) (vLeg K) false).base w :=
        congrArg (fun m => m.base w) e
      _ = (includeChart (uLeg K) (vLeg K) false).base ((uLeg K).base w) := rfl
      _ = x := (congrArg (fun t => (includeChart (uLeg K) (vLeg K) false).base t) hw).trans hy

theorem firstWire_preimage_B_in_v :
    (toOriginalHypersurface K).base ⁻¹' Set.range (exactPrincipalSpec (originalVWireSide K).b).base ⊆
      Set.range (vIntoWire K).base := by
  apply preimage_principal_in_v K
  intro y hb hv
  apply hb
  change uRead K (originalUWireSide K).a ∈ y.asIdeal
  rw [sub_eq_zero.mp (originalUSurface_firstCut_relA K)]
  change fullFirstURatio K * uRead K (originalUWireSide K).b ∈ y.asIdeal
  exact y.asIdeal.mul_mem_right _ hv

theorem firstWire_preimage_C_in_v :
    (toOriginalHypersurface K).base ⁻¹' Set.range (exactPrincipalSpec (originalVWireSide K).c).base ⊆
      Set.range (vIntoWire K).base := by
  apply preimage_principal_in_v K
  intro y hc hv
  apply hc
  change uRead K (originalUWireSide K).e ∈ y.asIdeal
  have he : uRead K (originalUWireSide K).e =
      -(originalUSurface_ratio K * uRead K (originalUWireSide K).c) := by
    calc
      _ = (originalUSurface_ratio K * uRead K (originalUWireSide K).c +
            uRead K (originalUWireSide K).e) -
          originalUSurface_ratio K * uRead K (originalUWireSide K).c := by rw [add_comm, add_sub_cancel_right]
      _ = _ := by rw [originalUSurface_firstCut_relD, zero_sub]
  rw [he]
  exact y.asIdeal.neg_mem (y.asIdeal.mul_mem_right _ hv)

#print axioms firstWire_preimage_B_in_v
#print axioms firstWire_preimage_C_in_v

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffVContainment
