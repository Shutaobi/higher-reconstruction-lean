import HigherReconstruction.HRFormsResum

/-! Arity cancellation at a cut. A directional insertion with j remaining
slots has arity j+1 and vanishes for j≥m. The two terms, unary at arity n
and binary at arity n−1, combine *before* using the source MC equation. -/
noncomputable section
namespace HigherReconstruction.HRForms.Resum
open Finset
variable {k U V Z : Type} [Field k] [CharZero k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 540000

theorem assemble (m : ℕ) (H : ℕ → U →ₗ[k] Z) (u v : U)
    (hh : ∀ j, m ≤ j → H j = 0) :
    (∑ n ∈ range (2*m+2), (n.factorial:k)⁻¹ •
       ((n.choose 1:k) • H (n-1) u + (n.choose 2:k) • H (n-2) v)) =
      ∑ j ∈ range (2*m), ((j.factorial:k)⁻¹) • H j (u + (2:k)⁻¹ • v) := by
  simp only [smul_add,sum_add_distrib]
  rw [shifted k (fun j => H j u) 1 (2*m+1),shifted k (fun j => H j v) 2 (2*m),
    sum_range_succ,divided,hh (2*m) (by omega),LinearMap.zero_apply,smul_zero,add_zero,
    show (Nat.factorial 1:k) = 1 by norm_num,inv_one,one_smul,
    show (Nat.factorial 2:k) = 2 by norm_num [Nat.factorial],smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    rw [map_add,map_smul,smul_add,divided,divided,smul_comm ((2:k)⁻¹) ((j.factorial:k)⁻¹)]

theorem sum_projected (m : ℕ) (A : V →ₗ[k] Z) (B : V →ₗ[k] V →ₗ[k] Z)
    (F : ℕ → V) (H : ℕ → U →ₗ[k] Z) (u v : U)
    (hf : ∀ j, m < j → F j = 0) (hh : ∀ j, m ≤ j → H j = 0)
    (hp : ∀ n, A (F n) + (2:k)⁻¹ •
      (∑ s : Finset (Fin n), B (F s.card) (F (n-s.card))) =
      (n.choose 1:k) • H (n-1) u + (n.choose 2:k) • H (n-2) v) :
    let y := ∑ j ∈ range (2*m+2), divided k F j
    A y + (2:k)⁻¹ • B y y =
      ∑ j ∈ range (2*m), ((j.factorial:k)⁻¹) • H j (u + (2:k)⁻¹ • v) := by
  have high (j : ℕ) (hj : m < j) : divided k F j = 0 := by rw [divided,hf j hj,smul_zero]
  dsimp only
  rw [← assemble m H u v hh,← full_triangle B (divided k F) m high,map_sum,smul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [← hp n,smul_add,smul_comm ((n.factorial:k)⁻¹) ((2:k)⁻¹),binomial]
  exact congrArg (fun a => a + (2:k)⁻¹ • diag B (divided k F) n) (map_smul A _ _)

#print axioms assemble
#print axioms sum_projected
end HigherReconstruction.HRForms.Resum
end
