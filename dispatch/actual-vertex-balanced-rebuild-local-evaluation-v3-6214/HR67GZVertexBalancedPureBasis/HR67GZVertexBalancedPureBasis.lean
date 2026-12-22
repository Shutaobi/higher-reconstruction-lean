import HigherReconstruction.HR67GZVertexBalancedAction

/-! Finite coordinate basis expansion inside the actual tensor over the
split vertex algebra. The displayed balancing is over k^I itself. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open scoped Classical TensorProduct BigOperators
universe u
variable {k I A B : Type u} [Field k]

theorem endpointTensor_constant_slide (left : A → I) (right : B → I)
    (a : A) (b : B) (x y : k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    ((Pi.single a (x*y) : A → k) ⊗ₜ[I → k] (Pi.single b 1 : B → k)) =
      ((Pi.single a x : A → k) ⊗ₜ[I → k] (Pi.single b y : B → k)) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  let s : I → k := fun _ => y
  have ha : s • (Pi.single a x : A → k) = Pi.single a (x*y) := by
    rw [endpoint_smul_single]
    change (Pi.single a (y*x) : A → k) = Pi.single a (x*y)
    exact congrArg (fun v : k => (Pi.single a v : A → k)) (mul_comm y x)
  have hb : s • (Pi.single b (1 : k) : B → k) = Pi.single b y := by
    rw [endpoint_smul_single]
    change (Pi.single b (y * 1) : B → k) = Pi.single b y
    rw [mul_one]
  change ((Pi.single a (x*y) : A → k) ⊗ₜ[I → k] (Pi.single b 1 : B → k)) =
    ((Pi.single a x : A → k) ⊗ₜ[I → k] (Pi.single b y : B → k))
  rw [← ha]
  exact (TensorProduct.smul_tmul (R:=I → k) s (Pi.single a x : A → k)
    (Pi.single b 1 : B → k)).trans (congrArg (TensorProduct.tmul (I → k) (Pi.single a x : A → k)) hb)

private theorem endpoint_sum_singles [Fintype A] (x : A → k) :
    (∑ a : A, (Pi.single a (x a) : A → k)) = x := by
  funext a
  let ev : (A → k) →ₗ[k] k :=
    ⟨⟨fun f => f a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ b : A, (Pi.single b (x b) : A → k)) = x a
  rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · change (Pi.single a (x a) : A → k) a = x a
    simp
  · intro b _ hb
    change (Pi.single b (x b) : A → k) a = 0
    simp [Ne.symm hb]

theorem endpointTensor_expand_pure [Fintype A] [Fintype B] (left : A → I) (right : B → I)
    (x : A → k) (y : B → k) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    x ⊗ₜ[I → k] y = ∑ a : A, ∑ b : B,
      ((Pi.single a (x a) : A → k) ⊗ₜ[I → k] (Pi.single b (y b) : B → k)) := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  change x ⊗ₜ[I → k] y = _
  calc
    x ⊗ₜ[I → k] y =
      (∑ a : A, (Pi.single a (x a) : A → k)) ⊗ₜ[I → k] (∑ b : B, (Pi.single b (y b) : B → k)) :=
      congrArg₂ (TensorProduct.tmul (I → k)) (endpoint_sum_singles x).symm (endpoint_sum_singles y).symm
    _ = _ := by
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl (fun a _ => TensorProduct.tmul_sum _ _ _)

#print axioms endpointTensor_constant_slide
#print axioms endpointTensor_expand_pure
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
