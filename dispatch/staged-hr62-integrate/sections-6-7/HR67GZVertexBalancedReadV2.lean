import HigherReconstruction.HR67GZVertexBalancedAction

/-! The actual universal evaluation map on matching endpoint pairs of
an arrow block and a path block. Multiplication at a matched pair is
balanced over the original product of vertex fields. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open scoped Classical TensorProduct
universe u
variable {k I A B : Type u} [Field k]

abbrev MatchingEndpointPair (left : A → I) (right : B → I) :=
  {p : A × B // left p.1 = right p.2}

def matchingEndpointLabel (left : A → I) (right : B → I)
    (p : MatchingEndpointPair left right) : I := left p.val.1

def matchingEndpointBilin (left : A → I) (right : B → I) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    letI := endpointModule (k:=k) (matchingEndpointLabel left right)
    (A → k) →ₗ[I → k] (B → k) →ₗ[I → k] (MatchingEndpointPair left right → k) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  letI : Module (I → k) (MatchingEndpointPair left right → k) :=
    endpointModule (k:=k) (matchingEndpointLabel left right)
  refine ⟨⟨fun x => ⟨⟨fun y p => x p.val.1 * y p.val.2, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro y z
    funext p
    change x p.val.1 * (y p.val.2 + z p.val.2) =
      x p.val.1 * y p.val.2 + x p.val.1 * z p.val.2
    exact mul_add _ _ _
  · intro c y
    funext p
    change x p.val.1 * (c (right p.val.2) * y p.val.2) =
      c (left p.val.1) * (x p.val.1 * y p.val.2)
    rw [← p.property]
    exact mul_left_comm _ _ _
  · intro x z
    apply LinearMap.ext
    intro y
    funext p
    change (x p.val.1 + z p.val.1) * y p.val.2 =
      x p.val.1 * y p.val.2 + z p.val.1 * y p.val.2
    exact add_mul _ _ _
  · intro c x
    apply LinearMap.ext
    intro y
    funext p
    change (c (left p.val.1) * x p.val.1) * y p.val.2 =
      c (left p.val.1) * (x p.val.1 * y p.val.2)
    exact mul_assoc _ _ _

def matchingEndpointTensorRead (left : A → I) (right : B → I) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    letI := endpointModule (k:=k) (matchingEndpointLabel left right)
    ((A → k) ⊗[I → k] (B → k)) →ₗ[I → k] (MatchingEndpointPair left right → k) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  letI : Module (I → k) (MatchingEndpointPair left right → k) :=
    endpointModule (k:=k) (matchingEndpointLabel left right)
  exact TensorProduct.lift (matchingEndpointBilin (k:=k) left right)

theorem matchingEndpointTensorRead_tmul (left : A → I) (right : B → I)
    (x : A → k) (y : B → k) (p : MatchingEndpointPair left right) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    matchingEndpointTensorRead (k:=k) left right (x ⊗ₜ[I → k] y) p = x p.val.1 * y p.val.2 := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  letI : Module (I → k) (MatchingEndpointPair left right → k) :=
    endpointModule (k:=k) (matchingEndpointLabel left right)
  change TensorProduct.lift (matchingEndpointBilin (k:=k) left right) (x ⊗ₜ[I → k] y) p = _
  rw [TensorProduct.lift.tmul]
  all_goals rfl

#print axioms matchingEndpointTensorRead
#print axioms matchingEndpointTensorRead_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
