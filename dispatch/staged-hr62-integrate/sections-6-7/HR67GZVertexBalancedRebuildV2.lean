import HigherReconstruction.HR67GZVertexBalancedRead
import HigherReconstruction.HR67GZVertexBalancedPureBasis

/-! Reconstruct a finite balanced tensor from its actual matching
coefficients: the distinct middle slots vanish by the original marks.
No choice of quotient representative is used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open scoped Classical TensorProduct BigOperators
universe u
variable {k I A B : Type u} [Field k] [Fintype A] [Fintype B]

def matchingEndpointTensorRebuild (left : A → I) (right : B → I)
    (f : MatchingEndpointPair left right → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    (A → k) ⊗[I → k] (B → k) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  exact ∑ a : A, ∑ b : B,
    if h : left a = right b then
      ((Pi.single a (f ⟨(a,b),h⟩) : A → k) ⊗ₜ[I → k] (Pi.single b 1 : B → k))
    else 0

private theorem matchingEndpointTensorRebuild_zero (left : A → I) (right : B → I) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    matchingEndpointTensorRebuild (k:=k) left right 0 = 0 := by
  rw [matchingEndpointTensorRebuild]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : left a = right b
  · simp [h]
  · simp [h]

omit [Fintype A] in
private theorem endpoint_single_add (a : A) (x y : k) :
    (Pi.single a (x+y) : A → k) = Pi.single a x + Pi.single a y := by
  funext b
  by_cases h : b = a
  · subst b
    simp
  · simp [h]

private theorem matchingEndpointTensorRebuild_add (left : A → I) (right : B → I)
    (f g : MatchingEndpointPair left right → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    matchingEndpointTensorRebuild left right (f+g) =
      matchingEndpointTensorRebuild left right f + matchingEndpointTensorRebuild left right g := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  simp only [matchingEndpointTensorRebuild]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : left a = right b
  · simp only [dif_pos h, Pi.add_apply]
    rw [endpoint_single_add, TensorProduct.add_tmul (R:=I → k)]
  · simp [h]

private theorem matchingEndpointTensorRebuild_tmul (left : A → I) (right : B → I)
    (x : A → k) (y : B → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    matchingEndpointTensorRebuild left right
      (matchingEndpointTensorRead (k:=k) left right (x ⊗ₜ[I → k] y)) = x ⊗ₜ[I → k] y := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  change matchingEndpointTensorRebuild left right
    (matchingEndpointTensorRead (k:=k) left right (x ⊗ₜ[I → k] y)) = x ⊗ₜ[I → k] y
  calc
    matchingEndpointTensorRebuild left right (matchingEndpointTensorRead (k:=k) left right (x ⊗ₜ[I → k] y)) =
        ∑ a : A, ∑ b : B, ((Pi.single a (x a) : A → k) ⊗ₜ[I → k] (Pi.single b (y b) : B → k)) := by
      rw [matchingEndpointTensorRebuild]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : left a = right b
      · rw [dif_pos h, matchingEndpointTensorRead_tmul]
        exact endpointTensor_constant_slide left right a b (x a) (y b)
      · rw [dif_neg h, crossedEndpointSingletonTensor left right a b (x a) (y b) h]
    _ = _ := (endpointTensor_expand_pure left right x y).symm

theorem matchingEndpointTensor_rebuild_read (left : A → I) (right : B → I) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    ∀ z : (A → k) ⊗[I → k] (B → k),
      matchingEndpointTensorRebuild left right (matchingEndpointTensorRead (k:=k) left right z) = z := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, matchingEndpointTensorRebuild_zero]
  | tmul x y => exact matchingEndpointTensorRebuild_tmul left right x y
  | add u v hu hv => rw [map_add, matchingEndpointTensorRebuild_add, hu, hv]

theorem matchingEndpointTensorRead_injective (left : A → I) (right : B → I) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    Function.Injective (matchingEndpointTensorRead (k:=k) left right) :=
  Function.LeftInverse.injective (matchingEndpointTensor_rebuild_read (k:=k) left right)

#print axioms matchingEndpointTensor_rebuild_read
#print axioms matchingEndpointTensorRead_injective
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
