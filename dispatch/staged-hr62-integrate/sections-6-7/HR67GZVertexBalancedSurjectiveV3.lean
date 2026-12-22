import HigherReconstruction.HR67GZVertexBalancedRead
import Mathlib.Data.Fintype.Prod

/-! Each actual matching endpoint coordinate is reached by its same
pure tensor, and the singletons give surjectivity on a finite block. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open scoped Classical TensorProduct BigOperators
universe u
variable {k I A B : Type u} [Field k] [Fintype A] [Fintype B]

theorem matchingEndpointTensorRead_surjective (left : A → I) (right : B → I) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    Function.Surjective (matchingEndpointTensorRead (k:=k) left right) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  letI : Module (I → k) (MatchingEndpointPair left right → k) :=
    endpointModule (k:=k) (matchingEndpointLabel left right)
  letI : Finite (MatchingEndpointPair left right) :=
    Finite.of_injective (fun z : MatchingEndpointPair left right => z.val) Subtype.val_injective
  letI : Fintype (MatchingEndpointPair left right) := Fintype.ofFinite _
  intro f
  refine ⟨∑ z : MatchingEndpointPair left right,
    ((Pi.single z.val.1 (f z) : A → k) ⊗ₜ[I → k] (Pi.single z.val.2 1 : B → k)), ?_⟩
  funext p
  rw [map_sum]
  let ev : (MatchingEndpointPair left right → k) →ₗ[k] k :=
    ⟨⟨fun f => f p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ z : MatchingEndpointPair left right, matchingEndpointTensorRead (k:=k) left right
      ((Pi.single z.val.1 (f z) : A → k) ⊗ₜ[I → k] (Pi.single z.val.2 1 : B → k))) = f p
  rw [map_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · change matchingEndpointTensorRead (k:=k) left right
      ((Pi.single p.val.1 (f p) : A → k) ⊗ₜ[I → k] (Pi.single p.val.2 1 : B → k)) p = f p
    rw [matchingEndpointTensorRead_tmul]
    simp
  · intro z _ hz
    change matchingEndpointTensorRead (k:=k) left right
      ((Pi.single z.val.1 (f z) : A → k) ⊗ₜ[I → k] (Pi.single z.val.2 1 : B → k)) p = 0
    rw [matchingEndpointTensorRead_tmul]
    by_cases h : p.val.1 = z.val.1
    · have h' : p.val.2 ≠ z.val.2 := by
        intro he
        exact hz (Subtype.ext (Prod.ext h.symm he.symm))
      simp [h']
    · simp [h]

#print axioms matchingEndpointTensorRead_surjective
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
