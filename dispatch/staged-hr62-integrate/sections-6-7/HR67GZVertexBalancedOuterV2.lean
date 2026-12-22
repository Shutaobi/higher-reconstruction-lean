import HigherReconstruction.HR67GZVertexBalancedRead

/-! Outer source and terminal label actions on the same tensor balanced at
the middle labels. These act by actual tensor maps and commute with the
matching-coordinate read; no completion is used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open scoped Classical TensorProduct
universe u
variable {k I A B : Type u} [Field k]

/-- Scaling by another label commutes with the middle scalar action. -/
def endpointOuterScale (middle outer : A → I) (s : I → k) :
    letI := endpointModule (k:=k) middle
    Module.End (I → k) (A → k) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) middle
  refine ⟨⟨fun x a => s (outer a) * x a, ?_⟩, ?_⟩
  · intro x y
    funext a
    change s (outer a) * (x a + y a) = s (outer a) * x a + s (outer a) * y a
    exact mul_add _ _ _
  · intro c x
    funext a
    change s (outer a) * (c (middle a) * x a) = c (middle a) * (s (outer a) * x a)
    exact mul_left_comm _ _ _

theorem endpointOuterScale_apply (middle outer : A → I) (s : I → k) (x : A → k) (a : A) :
    letI := endpointModule (k:=k) middle
    endpointOuterScale middle outer s x a = s (outer a) * x a := rfl

def matchingTensorOuterLeft (left : A → I) (right : B → I) (outer : A → I) (s : I → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    Module.End (I → k) ((A → k) ⊗[I → k] (B → k)) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  exact TensorProduct.map (endpointOuterScale left outer s)
    (LinearMap.id : (B → k) →ₗ[I → k] (B → k))

def matchingTensorOuterRight (left : A → I) (right : B → I) (outer : B → I) (s : I → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    Module.End (I → k) ((A → k) ⊗[I → k] (B → k)) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  exact TensorProduct.map (LinearMap.id : (A → k) →ₗ[I → k] (A → k))
    (endpointOuterScale right outer s)

theorem matchingTensorOuterLeft_tmul (left : A → I) (right : B → I)
    (outer : A → I) (s : I → k) (x : A → k) (y : B → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    matchingTensorOuterLeft left right outer s (x ⊗ₜ[I → k] y) =
      (endpointOuterScale left outer s x) ⊗ₜ[I → k] y := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  rw [matchingTensorOuterLeft, TensorProduct.map_tmul, LinearMap.id_apply]

theorem matchingTensorOuterRight_tmul (left : A → I) (right : B → I)
    (outer : B → I) (s : I → k) (x : A → k) (y : B → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    matchingTensorOuterRight left right outer s (x ⊗ₜ[I → k] y) =
      x ⊗ₜ[I → k] (endpointOuterScale right outer s y) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  rw [matchingTensorOuterRight, TensorProduct.map_tmul, LinearMap.id_apply]

/-- The outer action on the first factor is the first-coordinate label
action on the matching coefficients, not the middle action. -/
theorem matchingEndpointTensorRead_outerLeft (left : A → I) (right : B → I)
    (outer : A → I) (s : I → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    letI := endpointModule (k:=k) (matchingEndpointLabel left right)
    (matchingEndpointTensorRead (k:=k) left right).comp (matchingTensorOuterLeft left right outer s) =
      (endpointOuterScale (matchingEndpointLabel left right)
        (fun p => outer p.val.1) s).comp (matchingEndpointTensorRead (k:=k) left right) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  letI : Module (I → k) (MatchingEndpointPair left right → k) :=
    endpointModule (k:=k) (matchingEndpointLabel left right)
  apply TensorProduct.ext'
  intro x y
  funext p
  change matchingEndpointTensorRead (k:=k) left right
    (matchingTensorOuterLeft left right outer s (x ⊗ₜ[I → k] y)) p =
      s (outer p.val.1) * matchingEndpointTensorRead (k:=k) left right (x ⊗ₜ[I → k] y) p
  rw [matchingTensorOuterLeft_tmul, matchingEndpointTensorRead_tmul,
    matchingEndpointTensorRead_tmul, endpointOuterScale_apply]
  exact mul_assoc _ _ _

/-- The outer action on the last factor is the terminal label action
on the matching coefficients, not the middle action. -/
theorem matchingEndpointTensorRead_outerRight (left : A → I) (right : B → I)
    (outer : B → I) (s : I → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    letI := endpointModule (k:=k) (matchingEndpointLabel left right)
    (matchingEndpointTensorRead (k:=k) left right).comp (matchingTensorOuterRight left right outer s) =
      (endpointOuterScale (matchingEndpointLabel left right)
        (fun p => outer p.val.2) s).comp (matchingEndpointTensorRead (k:=k) left right) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  letI : Module (I → k) (MatchingEndpointPair left right → k) :=
    endpointModule (k:=k) (matchingEndpointLabel left right)
  apply TensorProduct.ext'
  intro x y
  funext p
  change matchingEndpointTensorRead (k:=k) left right
    (matchingTensorOuterRight left right outer s (x ⊗ₜ[I → k] y)) p =
      s (outer p.val.2) * matchingEndpointTensorRead (k:=k) left right (x ⊗ₜ[I → k] y) p
  rw [matchingTensorOuterRight_tmul, matchingEndpointTensorRead_tmul,
    matchingEndpointTensorRead_tmul, endpointOuterScale_apply]
  exact mul_left_comm _ _ _

#print axioms endpointOuterScale_apply
#print axioms matchingEndpointTensorRead_outerLeft
#print axioms matchingEndpointTensorRead_outerRight
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
