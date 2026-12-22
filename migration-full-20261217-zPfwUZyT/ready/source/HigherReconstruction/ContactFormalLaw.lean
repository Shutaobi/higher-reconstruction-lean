import HigherReconstruction.ContactFormalEndpoint

/-! A finite polynomial differential path evaluates to a contact relation
at its two endpoints when the derived backward maps are evaluated at 1. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

theorem value_constant (x : A) (m : ℕ) :
    valueAtOne (constant x) m = x := by
  unfold valueAtOne
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [constant]
  · intro j _ h
    simp [constant,h]

theorem evaluated_twisted_law (D L : ℕ → Module.End k A) (m n : ℕ)
    (hD : ∀ i, m < i → backward D i = 0) (hL : ∀ i, n < i → backward L i = 0)
    (hDL : ∀ i x y, L i (x*y) = D i x * y + x * L i y) (x y : A) :
    endAt L n (x*y) = endAt D m x * endAt L n y := by
  have eq : runAt (backward L) (x*y) =
      binConv (LinearMap.mul k A) (runAt (backward D) x) (runAt (backward L) y) :=
    funext fun i => backward_twisted_product (LinearMap.mul k A) D L hDL i x y
  rw [endAt_apply, endAt_apply, endAt_apply,
    valueAtOne_extend (runAt (backward L) (x*y)) n (m+n) (by omega)
      (fun i hi => by simp [runAt,hL i hi]), eq]
  exact valueAtOne_product (LinearMap.mul k A) _ _ m n
    (fun i hi => by simp [runAt,hD i hi]) (fun i hi => by simp [runAt,hL i hi])

theorem evaluated_transport (L : ℕ → Module.End k A) (m n : ℕ)
    (hL : ∀ i, m < i → backward L i = 0)
    (v : ℕ → A) (hv : ∀ i, n < i → v i = 0)
    (ode : HigherReconstruction.Moser.FormalFlow.deriv (k:=k) v = binConv evalPair L v) :
    endAt L m (valueAtOne v n) = v 0 := by
  rw [endAt]
  let B : Module.End k A →ₗ[k] A →ₗ[k] A := evalPair
  change B (valueAtOne (backward L) m) (valueAtOne v n) = _
  rw [← valueAtOne_product B (backward L) v m n hL hv]
  rw [transport_invariant L v ode, value_constant]

#print axioms evaluated_twisted_law
#print axioms evaluated_transport
end HigherReconstruction.ContactFormal
