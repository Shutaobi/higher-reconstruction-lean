import HigherReconstruction.HR67GZOriginalNativeVertexScalarSection
import HigherReconstruction.HR67GZOriginalFullPathAugmentationIdeal

/-! An array on the original complete path product is the diagonal
finite-vertex section precisely when no nonempty coefficient is present.
Its unique scalar vector is the actual augmentation read. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg PCTensor Literal
open scoped Classical
universe u
variable {k I J : Type u} [Field k] [Fintype I] (q : GradedQuiver I J)

theorem originalNativeVertexScalarSection_recovers_emptySupported (x : q.Path → k)
    (hx : ∀ p : q.Path, p.arrows ≠ [] → x p = 0) :
    chart.values (originalNativeVertexScalarSection q (originalFullPathAugmentRead q x)) = x := by
  funext p
  rw [originalNativeVertexScalarSection_coeff]
  by_cases h : p.arrows = []
  · rcases p with ⟨i, w, hw⟩
    change w = [] at h
    subst w
    exact (if_pos rfl).trans (originalFullPathAugmentRead_eval q x i)
  · exact (if_neg h).trans (hx p h).symm

theorem originalNativeVertexScalarSection_unique_emptySupported (x : q.Path → k) :
    (∃! s : I → k, chart.values (originalNativeVertexScalarSection q s) = x) ↔
      ∀ p : q.Path, p.arrows ≠ [] → x p = 0 := by
  constructor
  · rintro ⟨s, hs, _⟩ p hp
    rw [← hs, originalNativeVertexScalarSection_coeff]
    exact if_neg hp
  · intro hx
    refine ⟨originalFullPathAugmentRead q x,
      originalNativeVertexScalarSection_recovers_emptySupported q x hx, ?_⟩
    intro s hs
    have hr : originalFullPathAugmentRead q (chart.values (originalNativeVertexScalarSection q s)) =
        originalFullPathAugmentRead q x :=
      congrArg (fun z : q.Path → k => originalFullPathAugmentRead q z) hs
    exact (originalNativeVertexScalarSection_augment q s).symm.trans hr

#print axioms originalNativeVertexScalarSection_recovers_emptySupported
#print axioms originalNativeVertexScalarSection_unique_emptySupported
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
