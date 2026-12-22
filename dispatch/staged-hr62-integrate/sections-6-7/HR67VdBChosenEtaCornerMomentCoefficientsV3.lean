import HigherReconstruction.HR67VdBChosenLengthOnePairedBasis
import HigherReconstruction.HR67VdBChosenLengthTwoProduct

/-! A finite corner of the actual eta-dual coevaluation in the original
doubled native words. Both signed orders use the same chosen positive
basis and its opposite dual, not independently assigned coordinates. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg Literal
open scoped Classical BigOperators

universe u
variable {k I : Type u} [Field k] {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  (basis : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

def vdBChosenForwardGeneratorBlock (i j : I) (a : B i j) :
    VdBChosenGeneratorBlocks k W V :=
  (Pi.single i (Pi.single j (basis i j a)), 0)

omit [(i j : I) → Module k (V i j)] in
theorem vdBChosenForwardBlock_repr (i j : I) (a c : B i j) :
    (basis i j).repr ((vdBChosenForwardGeneratorBlock basis (V:=V) i j a).1 i j) c =
      (Finsupp.single a (1 : k)) c := by
  change (basis i j).repr
    ((Pi.single i (Pi.single j (basis i j a)) : ∀ s t, W s t) i j) c = _
  rw [Pi.single_eq_same, Pi.single_eq_same, Module.Basis.repr_self]

private theorem vdBChosenOppositeBlock_pair (i j : I) (a c : B i j) :
    eta i j ((vdBChosenReverseGeneratorBlock basis eta i j a).2.1 i j) (basis i j c) =
      (Finsupp.single c (1 : k)) a := by
  simpa only [vdBChosenNativeGeneratorMap_reverse] using
    vdBChosenNativeReverseGenerator_pair basis eta i j a c

def vdBChosenEtaMomentTerm (i j : I) (a : B i j) :
    (PCDual.GZ.gamma (vdBChosenQuiver B)).Path → k :=
  let u := vdBChosenNativeGeneratorMap basis eta (vdBChosenForwardGeneratorBlock basis i j a)
  let v := vdBChosenNativeGeneratorMap basis eta (vdBChosenReverseGeneratorBlock basis eta i j a)
  prod u v - prod v u

theorem vdBChosenEtaMomentTerm_forward_reverse (i j : I) (a c d : B i j) :
    vdBChosenEtaMomentTerm basis eta i j a
      (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
        (PCDual.GZ.original ⟨i,j,c⟩) (PCDual.GZ.reverse ⟨i,j,d⟩) rfl).val =
      (Finsupp.single a (1 : k)) c * (Finsupp.single d (1 : k)) a := by
  let p : (PCDual.GZ.gamma (vdBChosenQuiver B)).Path :=
    (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
      (PCDual.GZ.original ⟨i,j,c⟩) (PCDual.GZ.reverse ⟨i,j,d⟩) rfl).val
  let u := vdBChosenNativeGeneratorMap basis eta (vdBChosenForwardGeneratorBlock basis i j a)
  let v := vdBChosenNativeGeneratorMap basis eta (vdBChosenReverseGeneratorBlock basis eta i j a)
  change (prod u v p : k) - prod v u p = _
  dsimp only [u, v, p]
  rw [vdBChosenNativeProduct_forward_reverse, vdBChosenNativeProduct_forward_reverse,
    vdBChosenForwardBlock_repr, vdBChosenOppositeBlock_pair]
  simp [vdBChosenReverseGeneratorBlock]

theorem vdBChosenEtaMomentTerm_reverse_forward (i j : I) (a c d : B i j) :
    vdBChosenEtaMomentTerm basis eta i j a
      (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
        (PCDual.GZ.reverse ⟨i,j,c⟩) (PCDual.GZ.original ⟨i,j,d⟩) rfl).val =
      -((Finsupp.single c (1 : k)) a * (Finsupp.single a (1 : k)) d) := by
  let p : (PCDual.GZ.gamma (vdBChosenQuiver B)).Path :=
    (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
      (PCDual.GZ.reverse ⟨i,j,c⟩) (PCDual.GZ.original ⟨i,j,d⟩) rfl).val
  let u := vdBChosenNativeGeneratorMap basis eta (vdBChosenForwardGeneratorBlock basis i j a)
  let v := vdBChosenNativeGeneratorMap basis eta (vdBChosenReverseGeneratorBlock basis eta i j a)
  change (prod u v p : k) - prod v u p = _
  dsimp only [u, v, p]
  rw [vdBChosenNativeProduct_reverse_forward, vdBChosenNativeProduct_reverse_forward,
    vdBChosenForwardBlock_repr, vdBChosenOppositeBlock_pair]
  simp [vdBChosenForwardGeneratorBlock]

def vdBChosenEtaCornerMoment (i j : I) (s : Finset (B i j)) :
    (PCDual.GZ.gamma (vdBChosenQuiver B)).Path → k :=
  ∑ a ∈ s, vdBChosenEtaMomentTerm basis eta i j a

theorem vdBChosenEtaCornerMoment_forward_reverse (i j : I)
    (s : Finset (B i j)) (c d : B i j) :
    vdBChosenEtaCornerMoment basis eta i j s
      (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
        (PCDual.GZ.original ⟨i,j,c⟩) (PCDual.GZ.reverse ⟨i,j,d⟩) rfl).val =
      if c ∈ s ∧ c = d then 1 else 0 := by
  rw [vdBChosenEtaCornerMoment]
  let p := (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
    (PCDual.GZ.original ⟨i,j,c⟩) (PCDual.GZ.reverse ⟨i,j,d⟩) rfl).val
  let ev : ((PCDual.GZ.gamma (vdBChosenQuiver B)).Path → k) →ₗ[k] k :=
    ⟨⟨fun x => x p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ a ∈ s, vdBChosenEtaMomentTerm basis eta i j a) = _
  rw [map_sum]
  change (∑ a ∈ s, vdBChosenEtaMomentTerm basis eta i j a p) = _
  dsimp only [p]
  simp only [vdBChosenEtaMomentTerm_forward_reverse]
  by_cases hc : c ∈ s
  · rw [Finset.sum_eq_single_of_mem c hc]
    · by_cases hcd : c = d
      · subst d
        simp [hc]
      · rw [Finsupp.single_eq_of_ne hcd, mul_zero, if_neg (fun h => hcd h.2)]
    · intro a _ ha
      rw [Finsupp.single_eq_of_ne (Ne.symm ha), zero_mul]
  · rw [if_neg (fun h => hc h.1)]
    apply Finset.sum_eq_zero
    intro a ha
    have hca : c ≠ a := fun h => hc (h.symm ▸ ha)
    rw [Finsupp.single_eq_of_ne hca, zero_mul]

#print axioms vdBChosenForwardBlock_repr
#print axioms vdBChosenEtaMomentTerm_forward_reverse
#print axioms vdBChosenEtaMomentTerm_reverse_forward
#print axioms vdBChosenEtaCornerMoment_forward_reverse
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
