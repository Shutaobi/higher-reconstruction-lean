import HigherReconstruction.ContactAdicComplete
import HigherReconstruction.FormalSeriesPartial

/-! The one-vector part of the formal contact equation uses the actual
coordinate derivatives on multivariable power series. Positive order of
velocity coefficients forces ideal-order raising on all powers. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Series
open Finset Ideal MvPowerSeries FormalSeriesPartial

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
abbrev S := MvPowerSeries J k

def vector (a : J → S (k:=k) (J:=J)) : Module.End k (S (k:=k) (J:=J)) :=
  ∑ i, (LinearMap.mulLeft k (a i)).comp (coordDeriv (R:=k) i).toLinearMap

theorem vector_apply (a : J → S (k:=k) (J:=J)) (f : S (k:=k) (J:=J)) :
    vector a f = ∑ i, a i * coordDeriv (R:=k) i f := by
  simp [vector, LinearMap.sum_apply]

theorem vector_leibniz (a : J → S (k:=k) (J:=J)) (f g : S (k:=k) (J:=J)) :
    vector a (f*g) = vector a f*g + f*vector a g := by
  simp only [vector_apply, Derivation.leibniz, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem vector_mem (I : Ideal (S (k:=k) (J:=J))) (a : J → S (k:=k) (J:=J))
    (ha : ∀ i, a i ∈ I) (f : S (k:=k) (J:=J)) : vector a f ∈ I := by
  rw [vector_apply]
  exact I.sum_mem (fun i _ => I.mul_mem_right _ (ha i))

theorem vector_raises (I : Ideal (S (k:=k) (J:=J))) (a : J → S (k:=k) (J:=J))
    (ha : ∀ i, a i ∈ I^2) :
    ∀ p f, f ∈ I^p → vector a f ∈ I^(p+1) := by
  intro p
  induction p with
  | zero =>
    intro f _
    rw [zero_add, pow_one]
    exact Ideal.pow_le_self (by decide) (vector_mem (I^2) a ha f)
  | succ p ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro x hx y hy
      rw [vector_leibniz]
      apply (I^(p+1+1)).add_mem
      · rw [← show 2+p = p+1+1 by omega, pow_add]
        exact Ideal.mul_mem_mul (vector_mem (I^2) a ha x) hy
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hx (ih y hy)
    · intro x y hx hy
      exact map_add (vector a) x y ▸ (I^(p+1+1)).add_mem hx hy

theorem vector_time_bound (I : Ideal (S (k:=k) (J:=J)))
    (a : ℕ → J → S (k:=k) (J:=J))
    (d : ℕ → ℕ) (ha : ∀ n q, d n < q → ∀ i, a q i ∈ I^n) :
    ∀ n q, d n < q → ∀ f, vector (a q) f ∈ I^n :=
  fun n q h f => vector_mem (I^n) (a q) (ha n q h) f

#print axioms vector_leibniz
#print axioms vector_raises
end HigherReconstruction.ContactFormal.Series
