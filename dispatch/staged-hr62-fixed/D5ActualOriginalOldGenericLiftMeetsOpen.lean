import D5ActualOriginalOldGenericLiftDense

/-! Every nonempty open of the actual old graph contains the image
of its literal generic lift. Here the single point of the true
fraction field is checked by its prime ideal. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem originalOldSpecField_points_eq (E : Type u) [Field E]
    (x y : PrimeSpectrum E) : x = y := by
  have h (p : PrimeSpectrum E) : p.asIdeal = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    change a = 0
    by_contra ha₀
    have h1 : (1 : E) ∈ p.asIdeal := by
      simpa only [inv_mul_cancel₀ ha₀] using (Ideal.mul_mem_left p.asIdeal a⁻¹ ha)
    exact p.isPrime.ne_top (Ideal.eq_top_iff_one.mpr h1)
  exact PrimeSpectrum.ext ((h x).trans (h y).symm)

theorem actualOriginalOldWireGenericLift_range_in_open :
    letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
    ∀ B : (independentOldRawScheme K).Opens, Set.Nonempty B.1 →
      Set.range (originalOldWireGenericLift K).base ⊆ B.1 := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  let F := OriginalOldWireFunctionField K
  let η := originalOldWireGenericLift K
  have hd : DenseRange η.base := actualOriginalOldWireGenericLift_denseRange K
  intro B hB
  obtain ⟨z, hz⟩ := hB
  have hm : ∃ p : Spec (CommRingCat.of F), η.base p ∈ B.1 := by
    by_contra hn
    have hs : Set.range η.base ⊆ B.1ᶜ := by
      rintro _ ⟨p, rfl⟩ hp
      exact hn ⟨p, hp⟩
    exact (closure_minimal hs B.isOpen.isClosed_compl (hd z)) hz
  obtain ⟨q, hq⟩ := hm
  rintro _ ⟨p, rfl⟩
  change η.base p ∈ B.1
  have hpq : p = q := originalOldSpecField_points_eq F p q
  rwa [hpq]

#print axioms actualOriginalOldWireGenericLift_range_in_open
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
