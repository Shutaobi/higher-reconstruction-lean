import HigherReconstruction.ContactBarTensor
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! Derivative of the actual polynomial coalgebra path at zero gives
the coderivation identity. The argument is local in each bar word,
so global nilpotence of G−1 is not used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Polynomial Finset
open scoped TensorProduct

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

private def probeLeft (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (q : ℕ) (x : V) (l : V ⊗[k] V →ₗ[k] k) : k[X] :=
  ∑ i ∈ range (q+1), binomial k i * C (l (Δ ((N^i) x)))

private def probeRight (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (q : ℕ) (x : V) (l : V ⊗[k] V →ₗ[k] k) : k[X] :=
  ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
    (binomial k i * binomial k j) * C (l (TensorProduct.map (N^i) (N^j) (Δ x)))

omit [CharZero k] in
private theorem probeLeft_eval (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (q : ℕ) (x : V) (l : V ⊗[k] V →ₗ[k] k) (t : k) :
    (probeLeft Δ N q x l).eval t = l (Δ (pathAt N q t x)) := by
  simp [probeLeft,pathAt,eval_finset_sum,LinearMap.sum_apply]

omit [CharZero k] in
private theorem probeRight_eval (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (q : ℕ) (x : V) (l : V ⊗[k] V →ₗ[k] k) (t : k) :
    (probeRight Δ N q x l).eval t =
      l (TensorProduct.map (pathAt N q t) (pathAt N q t) (Δ x)) := by
  rw [map_pathAt]
  simp [probeRight,eval_finset_sum]

omit [CharZero k] in
private theorem probeLeft_diff (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (q : ℕ) (x : V) (l : V ⊗[k] V →ₗ[k] k) :
    (probeLeft Δ N q x l).derivative.eval 0 = l (Δ (logAt N q x)) := by
  simp [probeLeft,logAt,derivative_mul,eval_finset_sum,LinearMap.sum_apply]

omit [CharZero k] in
private theorem isolate (q : ℕ) (f : ℕ → k) :
    (∑ i ∈ range (q+1), (if i=0 then 1 else 0) * f i) = f 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    simp [hi]

private theorem probeRight_diff (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (q : ℕ) (x : V) (l : V ⊗[k] V →ₗ[k] k) :
    (probeRight Δ N q x l).derivative.eval 0 =
      l (TensorProduct.map (logAt N q) 1 (Δ x) + TensorProduct.map 1 (logAt N q) (Δ x)) := by
  let b := fun i => (binomial k i).derivative.eval 0
  let v := fun i j => l (TensorProduct.map (N^i) (N^j) (Δ x))
  have a : (probeRight Δ N q x l).derivative.eval 0 =
      (∑ i ∈ range (q+1), b i * v i 0) + ∑ j ∈ range (q+1), b j * v 0 j := by
    simp only [probeRight,derivative_sum,derivative_mul,derivative_C,mul_zero,add_zero,
      eval_finset_sum,eval_add,eval_mul,eval_C,binomial_at_zero]
    simp only [add_mul,Finset.sum_add_distrib]
    change (∑ i ∈ range (q+1), ∑ j ∈ range (q+1), b i * (if j=0 then 1 else 0) * v i j) +
      (∑ i ∈ range (q+1), ∑ j ∈ range (q+1), (if i=0 then 1 else 0) * b j * v i j) = _
    congr 1
    · apply sum_congr rfl
      intro i _
      calc
        _ = ∑ j ∈ range (q+1), (if j=0 then 1 else 0) * (b i * v i j) := by
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := isolate q _
    · rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [mul_assoc]
      exact isolate q (fun i => b j * v i j)
  rw [a]
  simp [b,v,logAt,map_sum_left',map_sum_right',TensorProduct.map_smul_left,
    TensorProduct.map_smul_right,LinearMap.sum_apply,LinearMap.smul_apply]

theorem log_coderivation_local (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (hg : ∀ x, Δ ((1+N) x) = TensorProduct.map (1+N) (1+N) (Δ x))
    (nil : LocallyNilpotent N) (x : V) :
    ∃ q : ℕ, ∀ r ≥ q,
      Δ (logAt N r x) =
        TensorProduct.map (logAt N r) 1 (Δ x) + TensorProduct.map 1 (logAt N r) (Δ x) := by
  obtain ⟨q,hq⟩ := nil x
  obtain ⟨s,hs⟩ := path_tensor_nat_local N nil (Δ x)
  refine ⟨max q s,?_⟩
  intro r hr
  let b := Module.Free.chooseBasis k (V ⊗[k] V)
  apply b.repr.injective
  ext i
  let l : V ⊗[k] V →ₗ[k] k := (Finsupp.lapply i).comp b.repr.toLinearMap
  have eq : probeLeft Δ N r x l = probeRight Δ N r x l := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=k))).mono
    rintro t ⟨m,rfl⟩
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, eval_sub, probeLeft_eval, probeRight_eval,
      path_nat_local N r m x (fun i hi => hq i (lt_of_le_of_lt ((le_max_left _ _).trans hr) hi)),
      hs r ((le_max_right _ _).trans hr) m, natural_coalgebra_powers Δ (1+N) hg, sub_self]
  have e := congrArg (fun P : k[X] => P.derivative.eval 0) eq
  dsimp only at e
  rw [probeLeft_diff,probeRight_diff] at e
  exact e

#print axioms log_coderivation_local
end HigherReconstruction.ContactFormal.BarLog
