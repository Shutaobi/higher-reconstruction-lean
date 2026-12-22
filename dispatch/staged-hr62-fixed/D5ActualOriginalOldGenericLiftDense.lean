import D5ActualOriginalOldBXFaithfulFieldInjective
import D5ActualOriginalOldWireBirationalWindow

/-! The exact old generic-field lift has dense image in the whole
independent old graph, not just in the affine double-principal
window. Both density statements concern the already chosen maps. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalKMIndependentOldRawAtlas HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualOriginalOldWireGenericLift_denseRange :
    letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
    DenseRange (originalOldWireGenericLift K).base := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  let A := HROriginalWireBase.Surface K
  let F := OriginalOldWireFunctionField K
  let f : A →+* F := algebraMap A F
  have hf : Function.Injective f := IsFractionRing.injective A F
  let g := originalOldWireBXToFaithfulField K f hf
  let l := exactSpecMap g
  let j := originalOldWireBXLiftIndependent K
  have hl : DenseRange l.base := by
    change DenseRange (PrimeSpectrum.comap g)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr
    have hk : RingHom.ker g = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot g).mp (originalOldWireBXToFaithfulField_injective K f hf)
    rw [hk]
    exact bot_le
  have hj : DenseRange j.base := originalOldWireBXLiftIndependent_denseRange K
  have hs : Set.range j.base ⊆ closure (Set.range (l ≫ j).base) := by
    rintro _ ⟨z, rfl⟩
    have ho : j.base z ∈ closure (j.base '' Set.range l.base) :=
      closure_subset_preimage_closure_image j.base.hom.continuous (hl z)
    apply closure_mono ?_ ho
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨w, ?_⟩
    rw [Scheme.comp_base_apply]
  change DenseRange (l ≫ j).base
  intro z
  exact (closure_minimal hs isClosed_closure) (hj z)

#print axioms actualOriginalOldWireGenericLift_denseRange
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
