import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Module.Pi

/-! The scalar idempotents of the actual split augmentation algebra,
precisely the Pi.single labels used by the native vertex section. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical BigOperators

universe u
variable (k : Type u) {I : Type u} [Field k]

abbrev vdBSplitVertex (i : I) : I → k := Pi.single i (1 : k)

theorem vdBSplitVertex_scalar (s : I → k) (i : I) :
    s * vdBSplitVertex k i = s i • vdBSplitVertex k i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [vdBSplitVertex]
  · simp [vdBSplitVertex, h]

theorem vdBSplitVertex_mul (i j : I) :
    vdBSplitVertex k i * vdBSplitVertex k j =
      if i = j then vdBSplitVertex k i else 0 := by
  rw [vdBSplitVertex_scalar]
  by_cases h : i = j
  · subst j
    simp [vdBSplitVertex]
  · simp [vdBSplitVertex, h, Ne.symm h]

theorem vdBSplitVertex_sum [Fintype I] :
    (∑ i : I, vdBSplitVertex k i) = (1 : I → k) := by
  funext i
  let ev : (I → k) →ₗ[k] k := ⟨⟨fun f => f i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ j : I, vdBSplitVertex k j) = 1
  rw [map_sum]
  change (∑ j : I, vdBSplitVertex k j i) = 1
  rw [Finset.sum_eq_single i]
  · simp [vdBSplitVertex]
  · intro j _ hj
    simp [vdBSplitVertex, Ne.symm hj]
  · intro h
    exact (h (Finset.mem_univ i)).elim

#print axioms vdBSplitVertex_scalar
#print axioms vdBSplitVertex_mul
#print axioms vdBSplitVertex_sum
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
