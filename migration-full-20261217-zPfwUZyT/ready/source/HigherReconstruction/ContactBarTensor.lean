import HigherReconstruction.ContactBarPower
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! The coalgebra exponential is interpolated on each actual tensor,
with a bound chosen from local nilpotence. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Finset
open scoped TensorProduct

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

omit [CharZero k] in
theorem map_sum_left' {J : Type*} (s : Finset J) (f : J → Module.End k V) (g : Module.End k V) :
    TensorProduct.map (∑ j ∈ s, f j) g = ∑ j ∈ s, TensorProduct.map (f j) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, TensorProduct.map_add_left, ih, sum_insert hi]

omit [CharZero k] in
theorem map_sum_right' {J : Type*} (s : Finset J) (f : Module.End k V) (g : J → Module.End k V) :
    TensorProduct.map f (∑ j ∈ s, g j) = ∑ j ∈ s, TensorProduct.map f (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, TensorProduct.map_add_right, ih, sum_insert hi]

omit [CharZero k] in
theorem map_pathAt (N : Module.End k V) (q : ℕ) (t : k) (y : V ⊗[k] V) :
    TensorProduct.map (pathAt N q t) (pathAt N q t) y =
      ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
        ((binomial k i).eval t * (binomial k j).eval t) • TensorProduct.map (N^i) (N^j) y := by
  simp [pathAt,map_sum_left',map_sum_right',TensorProduct.map_smul_left,
    TensorProduct.map_smul_right,LinearMap.sum_apply,LinearMap.smul_apply,smul_smul,Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

def LocallyNilpotent (N : Module.End k V) : Prop :=
  ∀ x, ∃ q : ℕ, ∀ i, q < i → (N^i) x = 0

theorem path_tensor_nat_local (N : Module.End k V) (nil : LocallyNilpotent N) (y : V ⊗[k] V) :
    ∃ q : ℕ, ∀ r ≥ q, ∀ m : ℕ,
      TensorProduct.map (pathAt N r (m:k)) (pathAt N r (m:k)) y =
        TensorProduct.map ((1+N)^m) ((1+N)^m) y := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ => by simp⟩
  | tmul x y =>
    obtain ⟨a,ha⟩ := nil x
    obtain ⟨b,hb⟩ := nil y
    refine ⟨max a b,?_⟩
    intro r hr m
    simp only [TensorProduct.map_tmul]
    rw [path_nat_local N r m x (fun i hi => ha i (lt_of_le_of_lt ((le_max_left _ _).trans hr) hi)),
        path_nat_local N r m y (fun i hi => hb i (lt_of_le_of_lt ((le_max_right _ _).trans hr) hi))]
  | add x y ihx ihy =>
    obtain ⟨a,ha⟩ := ihx
    obtain ⟨b,hb⟩ := ihy
    refine ⟨max a b,?_⟩
    intro r hr m
    rw [map_add,map_add,ha r ((le_max_left _ _).trans hr),hb r ((le_max_right _ _).trans hr)]

omit [CharZero k] in
theorem natural_coalgebra_powers (Δ : V →ₗ[k] V ⊗[k] V) (G : Module.End k V)
    (hg : ∀ x, Δ (G x) = TensorProduct.map G G (Δ x)) :
    ∀ m x, Δ ((G^m) x) = TensorProduct.map (G^m) (G^m) (Δ x) := by
  intro m
  induction m with
  | zero => intro x; simp [Module.End.one_eq_id, TensorProduct.map_id]
  | succ m ih =>
    intro x
    rw [pow_succ',Module.End.mul_apply,hg,ih]
    change (TensorProduct.map G G).comp (TensorProduct.map (G^m) (G^m)) (Δ x) =
      TensorProduct.map (G * G^m) (G * G^m) (Δ x)
    rw [← TensorProduct.map_comp]
    rfl

#print axioms path_tensor_nat_local
#print axioms natural_coalgebra_powers
end HigherReconstruction.ContactFormal.BarLog
