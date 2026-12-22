import HigherReconstruction.HR67GZOriginalAugmentationLengthOneProduct

/-! The split vertex scalar section on all complete original path
coordinates. It has no coefficients at nonempty paths. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg PCTensor Literal
open scoped Classical BigOperators

universe u
variable {k I J : Type u} [Field k] [Fintype I] (q : GradedQuiver I J)

def originalNativeVertexScalarSection :
    (I → k) →ₗ[k] Dual k (Test k I J q) where
  toFun s := ∑ i : I, s i • vertex (q:=q) i
  map_add' s t := by
    change (∑ i : I, (s i + t i) • vertex (q:=q) i) =
      (∑ i : I, s i • vertex (q:=q) i) + (∑ i : I, t i • vertex (q:=q) i)
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c s := by
    change (∑ i : I, (c * s i) • vertex (q:=q) i) =
      c • (∑ i : I, s i • vertex (q:=q) i)
    simp only [mul_smul, Finset.smul_sum]

theorem originalNativeVertexScalarSection_coeff (s : I → k) (p : q.Path) :
    chart.values (originalNativeVertexScalarSection q s) p =
      if p.arrows = [] then s p.start else 0 := by
  change chart.values (∑ i : I, s i • vertex (q:=q) i) p = _
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, vertex, LinearEquiv.apply_symm_apply]
  by_cases hp : p.arrows = []
  · rw [if_pos hp, Finset.sum_eq_single p.start]
    · simp [hp]
    · intro i _ hi
      simp [hp, Ne.symm hi]
    · intro h
      exact (h (Finset.mem_univ p.start)).elim
  · simp [hp]

theorem originalNativeVertexScalarSection_augment (s : I → k) :
    originalNativeZeroAugment (degreeProjection 0
      (chart.values (originalNativeVertexScalarSection q s))) = s := by
  funext i
  rw [originalNativeZeroAugment_projection_read,
    originalNativeVertexScalarSection_coeff]
  exact if_pos rfl

#print axioms originalNativeVertexScalarSection_coeff
#print axioms originalNativeVertexScalarSection_augment
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
