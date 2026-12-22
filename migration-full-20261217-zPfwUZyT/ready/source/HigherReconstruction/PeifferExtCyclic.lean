import HigherReconstruction.PeifferExtTest

/-! # The finite and unrestricted versions of the global-dimension hypothesis coincide
For the forward implication only resolutions of A/I are used; the
argument works for one-sided ideals in the noncommutative case. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A K P X M : Type u} [Ring A]
  [AddCommGroup K] [Module A K] [AddCommGroup P] [Module A P]
  [AddCommGroup X] [Module A X] [AddCommGroup M] [Module A M]

open ExtTest
variable (k : Type u) [Field k] [Algebra k A]
  (T : Type u) [CommRing T] [Algebra T A]

theorem resolution_test [Module T X] [IsScalarTower T A X] [Module.Finite T X]
    {m n : ℕ} (r : Resolution T A X m) (le : m ≤ n) : Test k A n X := by
  induction r generalizing n with
  | base X => exact fun _ => Embedding.projective_lifts _
  | step i p inj onto e _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact (ExtTest.shift k n i p inj onto e).mpr (ih (by omega))

variable [Module.Finite T A]

include k in
theorem cyclic_criterion (n : ℕ)
    (h : ∀ I : Ideal A, ∃ m ≤ n, Resolution T A (A ⧸ I) m) :
    ∀ (X : Type u) [AddCommGroup X] [Module A X], Syzygy A n X := by
  intro X _ _
  apply ExtTest.syzygy k
  apply ExtTest.cyclic k
  intro I
  obtain ⟨m,le,r⟩ := h I
  exact resolution_test k T r le

include k in
theorem ThreeBound.to_third (h : ThreeBound T A) : ThirdProjective A :=
  cyclic_criterion k T 3 fun I => h (A ⧸ I)

include k in
theorem ordinary_iff_finite [IsNoetherianRing T] : ThirdProjective A ↔ ThreeBound T A :=
  ⟨ThirdProjective.finite A T, ThreeBound.to_third k T⟩

#print axioms resolution_test
#print axioms cyclic_criterion
#print axioms ordinary_iff_finite
end HigherReconstruction.FiniteQuotient

