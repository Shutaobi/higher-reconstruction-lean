import D5ActualOriginalOldRawFrameDenseDomain
import HROriginalKMIndependentOldRawDense

/-! The actual single dense marked scheme has dense image in the
independently printed old closure, not just in one convenient
chart: each of the literal 32 affine quotient restrictions is
dense and reads precisely the same global arrow. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open HROriginalKMRawAllExactPullbacks HROriginalKMMonoFamilyAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldRawDense_denseRange : DenseRange (independentOldRawDense K).base := by
  intro x
  obtain ⟨a, y, hy⟩ := (independentOldRawAtlas K).glueData.ι_jointly_surjective x
  let j := independentOldRawChartIncl K a.down
  let m := originalRawFrameDenseToClosure K a.down.1 a.down.2
  have hj : j.base y = x := hy
  have hm : y ∈ closure (Set.range m.base) :=
    originalOldRawFrameDense_dense K a.down y
  have hmem : j.base y ∈ closure (j.base '' Set.range m.base) :=
    closure_subset_preimage_closure_image j.base.hom.continuous hm
  have hsub : j.base '' Set.range m.base ⊆ Set.range (independentOldRawDense K).base := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨p, ?_⟩
    have h := congrArg (fun g : independentOldRawDenseSpec K ⟶ independentOldRawScheme K =>
      g.base p) (independentOldRawDense_reads K a.down)
    exact h.symm
  rw [← hj]
  exact closure_mono hsub hmem

theorem independentOldRawScheme_isIrreducible :
    IsIrreducible (Set.univ : Set (independentOldRawScheme K)) := by
  letI : IsDomain (OldVDenseU K) := originalOldDenseU_isDomain K
  let A : CommRingCat.{u} := CommRingCat.of (OldVDenseU K)
  letI : IsDomain A := show IsDomain (OldVDenseU K) from originalOldDenseU_isDomain K
  have hs : IsIrreducible (Set.univ : Set (independentOldRawDenseSpec K)) := by
    change IsIrreducible (Set.univ : Set (PrimeSpectrum A))
    exact IrreducibleSpace.isIrreducible_univ (PrimeSpectrum A)
  have h : IsIrreducible (Set.range (independentOldRawDense K).base) := by
    have ht := hs.image (independentOldRawDense K).base
      (independentOldRawDense K).base.hom.continuous.continuousOn
    simpa only [Set.image_univ] using ht
  have hd : Dense (Set.range (independentOldRawDense K).base) := independentOldRawDense_denseRange K
  rw [← hd.closure_eq]
  exact h.closure

#print axioms independentOldRawDense_denseRange
#print axioms independentOldRawScheme_isIrreducible
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
end
