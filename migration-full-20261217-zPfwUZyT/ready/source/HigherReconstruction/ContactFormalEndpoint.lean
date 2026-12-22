import HigherReconstruction.ContactFormalOperatorBound
import Mathlib.RingTheory.Nilpotent.Basic

/-! Algebraic evaluation of the backward contact operator at time 1. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def endAt (A : ℕ → Module.End k V) (N : ℕ) : Module.End k V :=
  valueAtOne (backward A) N

theorem endAt_apply (A : ℕ → Module.End k V) (N : ℕ) (x : V) :
    endAt A N x = valueAtOne (runAt (backward A) x) N := by
  simp [endAt, valueAtOne, runAt, LinearMap.sum_apply]

theorem endAt_sub_id_raises (F : ℕ → Submodule k V) (step : ∀ p, F (p+1) ≤ F p)
    (A : ℕ → Module.End k V) (d : ℕ) (hAd : ∀ i, d < i → A i = 0)
    (hAF : ∀ i r v, v ∈ F r → A i v ∈ F (r+1)) (N p : ℕ) (x : V)
    (hx : x ∈ F p) :
    (endAt A N - 1) x ∈ F (p+1) := by
  rw [LinearMap.sub_apply, Module.End.one_apply, endAt_apply]
  rw [valueAtOne, sum_range_succ']
  have h0 : runAt (backward A) x 0 = x := by simp [runAt,backward]
  rw [h0, add_sub_cancel_right]
  apply (F (p+1)).sum_mem
  intro i _
  exact backward_coeff_bound F step A d hAd hAF 0 p (i+1) x (by simp) hx

theorem nilpotent_of_raises (F : ℕ → Submodule k V) (L : Module.End k V) (r : ℕ)
    (F0 : F 0 = ⊤) (Fn : F r = ⊥) (h : ∀ p x, x ∈ F p → L x ∈ F (p+1)) :
    IsNilpotent L := by
  have m : ∀ a x, (L ^ a) x ∈ F a := by
    intro a x
    induction a with
    | zero => rw [F0]; simp
    | succ a ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact h a _ ih
  refine ⟨r, ?_⟩
  ext x
  have hx := m r x
  rwa [Fn, Submodule.mem_bot] at hx

theorem endAt_bijective (F : ℕ → Submodule k V) (step : ∀ p, F (p+1) ≤ F p)
    (A : ℕ → Module.End k V) (d : ℕ) (hAd : ∀ i, d < i → A i = 0)
    (hAF : ∀ i r v, v ∈ F r → A i v ∈ F (r+1)) (N r : ℕ)
    (F0 : F 0 = ⊤) (Fn : F r = ⊥) : Function.Bijective (endAt A N) := by
  let G := endAt A N
  have hG : IsNilpotent (G - 1) := nilpotent_of_raises F _ r F0 Fn
    (fun i x hx => endAt_sub_id_raises F step A d hAd hAF N i x hx)
  have u : IsUnit G := by simpa using hG.isUnit_one_add
  obtain ⟨u, hu⟩ := u
  let H : Module.End k V := ↑(u⁻¹)
  have eq : H * G = 1 := by rw [← hu]; exact u.inv_val
  have qe : G * H = 1 := by rw [← hu]; exact u.val_inv
  exact ⟨(fun x y he => by
           have e := congrArg H he
           change (H * G) x = (H * G) y at e
           simpa [eq] using e),
         (fun y => ⟨H y, show (G * H) y = y by rw [qe,Module.End.one_apply]⟩)⟩

#print axioms endAt_bijective
end HigherReconstruction.ContactFormal
