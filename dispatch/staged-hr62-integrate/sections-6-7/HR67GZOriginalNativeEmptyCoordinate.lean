import HigherReconstruction.HR67GZOriginalNativeContinuousCharacter

/-! The same continuous scalar character is its prescribed empty path
coordinate if it reads the labelled vertices as the corresponding
Kronecker deltas. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped BigOperators Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
local notation "T" => (Dual k (Test k I J q))

def originalNativeEmptyPath (q : GradedQuiver I J) (i : I) : q.Path := ⟨i,[],trivial⟩

theorem originalNativeVertex_emptyCoordinate (i j : I) :
    chart.values (vertex (k:=k) (q:=q) j) (originalNativeEmptyPath q i) =
      (Pi.single j (1 : k) : I → k) i := by
  rw [vertex,LinearEquiv.apply_symm_apply]
  change (if i = j ∧ ([] : List J) = [] then 1 else 0) = _
  by_cases h : i = j <;> simp [Pi.single_apply,h]

theorem originalNativeContinuousCharacter_emptyCoordinate [Fintype I]
    (i : I) (L : T →ₗ[k] k) (cont : @Continuous _ _ (weak k (Test k I J q)) ⊥ L)
    (one : L (unit (q:=q)) = 1)
    (mul : ∀ x y, L (convolution x y) = L x * L y)
    (marks : ∀ j, L (vertex (q:=q) j) = (Pi.single j (1:k) : I → k) i)
    (x : T) : L x = chart.values x (originalNativeEmptyPath q i) := by
  let c (j : I) : k := chart.values x (originalNativeEmptyPath q j)
  let z : T := ∑ j : I, c j • vertex (q:=q) j
  have hz (j : I) : chart.values z (originalNativeEmptyPath q j) = c j := by
    change chart.values (∑ a : I, c a • vertex a) (originalNativeEmptyPath q j) = c j
    rw [map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,originalNativeVertex_emptyCoordinate]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_apply]
    · intro a _ ha
      rw [Pi.single_eq_of_ne (Ne.symm ha),smul_zero]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hf : OriginalLengthFloor 1 (chart.values (x-z)) := by
    intro p hp
    have he : p.arrows = [] := List.length_eq_zero_iff.mp (by omega)
    have H : p = originalNativeEmptyPath q p.start := by
      cases p with
      | mk v w h =>
        change w = [] at he
        cases he
        rfl
    rw [H,map_sub,Pi.sub_apply,hz]
    exact sub_self _
  have hL := originalNativeContinuousCharacter_positive_zero L cont one mul (x-z) hf
  have h : L x = L z := sub_eq_zero.mp ((map_sub L x z).symm.trans hL)
  change L x = c i
  refine h.trans ?_
  change L (∑ j : I, c j • vertex j) = c i
  rw [map_sum]
  simp only [map_smul,marks]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro j _ hj
    rw [Pi.single_eq_of_ne (Ne.symm hj),smul_zero]
  · intro H
    exact (H (Finset.mem_univ i)).elim

#print axioms originalNativeVertex_emptyCoordinate
#print axioms originalNativeContinuousCharacter_emptyCoordinate
end HigherReconstruction.PCDual.GZ.Literal
end
