import HROriginalKMOriginalFirstWireOffVContainment

/-! The original U chart contains the exact preimages of D(A),D(D):
the other chart's wire relation forces its real reciprocal U open. -/
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffUContainment
open HROriginalFirstVWireSide HROriginalWireBase
open HROriginalFirstWire HROriginalFirstRefinement HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

attribute [local instance] uLeg_open vLeg_open

abbrev uIntoWire : Spec (CommRingCat.of (FirstUProductCut K)) ⟶ firstWire K :=
  includeChart (uLeg K) (vLeg K) false

theorem uIntoWire_open : IsOpenImmersion (uIntoWire K) := includeChart_open _ _ _

private theorem vLeg_range_off :
    Set.range (vLeg K).base = (PrimeSpectrum.basicOpen (fullFirstVRatio K) :
      Set (PrimeSpectrum (FirstVProductCut K))) :=
  PrimeSpectrum.localization_away_comap_range (FullFirstVReciprocal K) (fullFirstVRatio K)

private theorem preimage_principal_in_u (q : HROriginalWireBase.Surface K)
    (cut : ∀ y : PrimeSpectrum (FirstVProductCut K), vRead K q ∉ y.asIdeal →
      fullFirstVRatio K ∉ y.asIdeal) :
    (toOriginalHypersurface K).base ⁻¹' Set.range (exactPrincipalSpec q).base ⊆ Set.range (uIntoWire K).base := by
  intro x hx
  obtain ⟨b, y, hy⟩ := original_first_cover K x
  cases b with
  | false => exact ⟨y, hy⟩
  | true =>
    have hp : (vProjection K).base y = (toOriginalHypersurface K).base x := by
      calc
        _ = (includeChart (uLeg K) (vLeg K) true ≫ toOriginalHypersurface K).base y :=
          congrArg (fun f => f.base y) (projection_on_v K).symm
        _ = (toOriginalHypersurface K).base ((includeChart (uLeg K) (vLeg K) true).base y) := rfl
        _ = _ := congrArg (fun t : firstWire K => (toOriginalHypersurface K).base t) hy
    have h : (vProjection K).base y ∈ (PrimeSpectrum.basicOpen q : Set (PrimeSpectrum (HROriginalWireBase.Surface K))) := by
      rw [hp, ← exactPrincipalSpec_range q]
      exact hx
    change vRead K q ∉ y.asIdeal at h
    have hu : y ∈ Set.range (vLeg K).base := by
      rw [vLeg_range_off K]
      exact cut y h
    obtain ⟨w, hw⟩ := hu
    refine ⟨(uLeg K).base w, ?_⟩
    change (includeChart (uLeg K) (vLeg K) false).base ((uLeg K).base w) = x
    have e : uLeg K ≫ includeChart (uLeg K) (vLeg K) false =
        vLeg K ≫ includeChart (uLeg K) (vLeg K) true :=
      (common_chart_agrees (uLeg K) (vLeg K) false).trans
        (common_chart_agrees (uLeg K) (vLeg K) true).symm
    calc
      _ = (uLeg K ≫ includeChart (uLeg K) (vLeg K) false).base w := rfl
      _ = (vLeg K ≫ includeChart (uLeg K) (vLeg K) true).base w :=
        congrArg (fun m => m.base w) e
      _ = (includeChart (uLeg K) (vLeg K) true).base ((vLeg K).base w) := rfl
      _ = x := (congrArg (fun t => (includeChart (uLeg K) (vLeg K) true).base t) hw).trans hy

theorem firstWire_preimage_A_in_u :
    (toOriginalHypersurface K).base ⁻¹' Set.range (exactPrincipalSpec (originalVWireSide K).a).base ⊆
      Set.range (uIntoWire K).base := by
  apply preimage_principal_in_u K
  intro y ha hu
  apply ha
  rw [sub_eq_zero.mp (originalVSurface_firstCut_relA K)]
  change fullFirstVRatio K * vRead K (originalVWireSide K).b ∈ y.asIdeal
  exact y.asIdeal.mul_mem_right _ hu

theorem firstWire_preimage_D_in_u :
    (toOriginalHypersurface K).base ⁻¹' Set.range (exactPrincipalSpec (originalVWireSide K).e).base ⊆
      Set.range (uIntoWire K).base := by
  apply preimage_principal_in_u K
  intro y hd hu
  apply hd
  have he : vRead K (originalVWireSide K).e =
      -(originalVSurface_ratio K * vRead K (originalVWireSide K).c) := by
    calc
      _ = (originalVSurface_ratio K * vRead K (originalVWireSide K).c +
            vRead K (originalVWireSide K).e) -
          originalVSurface_ratio K * vRead K (originalVWireSide K).c := by rw [add_comm, add_sub_cancel_right]
      _ = _ := by rw [originalVSurface_firstCut_relD, zero_sub]
  rw [he]
  exact y.asIdeal.neg_mem (y.asIdeal.mul_mem_right _ hu)

#print axioms firstWire_preimage_A_in_u
#print axioms firstWire_preimage_D_in_u
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffUContainment
