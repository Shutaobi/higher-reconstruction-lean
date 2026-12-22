import HigherReconstruction.HR67VdBChosenGeneratorLiteralAtoms
import HigherReconstruction.HR67GZOriginalPrimitiveSigmaAction
import HigherReconstruction.HR67GZOriginalTimeAggregate

/-! Assemble both ordered eta-pair words over the same finite Sigma
family, and evaluate the actual split separability tensor on each
endpoint. This prepares the finite time formula only. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg Literal
open scoped Classical BigOperators TensorProduct

universe u
variable {k I : Type u} [Field k] {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  (basis : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

theorem vdBChosenEtaMomentTerm_isOriginal (i j : I) (a : B i j) :
    vdBChosenEtaMomentTerm basis eta i j a =
      originalUncutMomentTerm (k:=k) (vdBChosenQuiver B) ⟨i,j,a⟩ := by
  change prod (vdBChosenNativeGeneratorMap basis eta (vdBChosenForwardGeneratorBlock basis i j a))
      (vdBChosenNativeGeneratorMap basis eta (vdBChosenReverseGeneratorBlock basis eta i j a)) -
    prod (vdBChosenNativeGeneratorMap basis eta (vdBChosenReverseGeneratorBlock basis eta i j a))
      (vdBChosenNativeGeneratorMap basis eta (vdBChosenForwardGeneratorBlock basis i j a)) = _
  rw [vdBChosenNativeForwardGenerator_atom, vdBChosenNativeReverseGenerator_atom,
    originalUncutMomentTerm]
  rfl

def vdBChosenEtaTotalMoment (s : Finset (VdBChosenArrowIndex B)) :
    (PCDual.GZ.gamma (vdBChosenQuiver B)).Path → k :=
  ∑ a ∈ s, vdBChosenEtaMomentTerm basis eta a.1 a.2.1 a.2.2

theorem vdBChosenEtaTotalMoment_isOriginal (s : Finset (VdBChosenArrowIndex B)) :
    vdBChosenEtaTotalMoment basis eta s = originalUncutMoment (k:=k) (vdBChosenQuiver B) s := by
  unfold vdBChosenEtaTotalMoment originalUncutMoment
  apply Finset.sum_congr rfl
  rintro ⟨i,j,a⟩ _
  exact vdBChosenEtaMomentTerm_isOriginal basis eta i j a

private theorem vdBOriginalBracket_end_support
    (s : Finset (VdBChosenArrowIndex B)) (i : I)
    (p : (PCDual.GZ.gamma (vdBChosenQuiver B)).Path)
    (h : finish (PCDual.GZ.gamma (vdBChosenQuiver B)) p.start p.arrows ≠ i) :
    bracket (vdBChosenQuiver B) k s i p = 0 := by
  rw [originalTime_bracket_support_value]
  apply Finset.sum_eq_zero
  intro a _
  have h₁ : ¬((vdBChosenQuiver B).src a = i ∧ p.start = i ∧
      p.arrows = [PCDual.GZ.original a, PCDual.GZ.reverse a]) := by
    intro ha
    apply h
    rw [ha.2.2]
    exact ha.1
  have h₂ : ¬((vdBChosenQuiver B).dst a = i ∧ p.start = i ∧
      p.arrows = [PCDual.GZ.reverse a, PCDual.GZ.original a]) := by
    intro ha
    apply h
    rw [ha.2.2]
    exact ha.1
  rw [if_neg h₁, if_neg h₂, sub_zero]

theorem vdBChosenEtaTotalMoment_primitive [Fintype I]
    (s : Finset (VdBChosenArrowIndex B)) (i j : I) :
    vdBOriginalNativeSigmaAction (PCDual.GZ.gamma (vdBChosenQuiver B))
      (vdBChosenEtaTotalMoment basis eta s) (vdBSplitVertex k i ⊗ₜ[k] vdBSplitVertex k j) =
      if i = j then bracket (vdBChosenQuiver B) k s i else 0 := by
  rw [vdBOriginalNativeSigmaAction_piece, ← prod_assoc,
    vdBChosenEtaTotalMoment_isOriginal, originalUncutMoment_project]
  funext p
  rw [originalCoefficientVertex_right]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    by_cases hp : finish (PCDual.GZ.gamma (vdBChosenQuiver B)) p.start p.arrows = i
    · rw [if_pos hp]
    · rw [if_neg hp, vdBOriginalBracket_end_support (k:=k) s i p hp]
  · rw [if_neg hij]
    by_cases hp : finish (PCDual.GZ.gamma (vdBChosenQuiver B)) p.start p.arrows = j
    · rw [if_pos hp]
      exact vdBOriginalBracket_end_support (k:=k) s i p (fun hi => hij (hi.symm.trans hp))
    · rw [if_neg hp]
      rfl

theorem vdBChosenEtaTotalMoment_sigma [Fintype I] (s : Finset (VdBChosenArrowIndex B)) :
    vdBOriginalNativeSigmaAction (PCDual.GZ.gamma (vdBChosenQuiver B))
        (vdBChosenEtaTotalMoment basis eta s) (vdBOriginalSplitSigma (k:=k) (I:=I)) =
      ∑ i : I, bracket (vdBChosenQuiver B) k s i := by
  rw [vdBOriginalSplitSigma, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vdBChosenEtaTotalMoment_primitive, if_pos rfl]

#print axioms vdBChosenEtaMomentTerm_isOriginal
#print axioms vdBChosenEtaTotalMoment_isOriginal
#print axioms vdBChosenEtaTotalMoment_primitive
#print axioms vdBChosenEtaTotalMoment_sigma
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
