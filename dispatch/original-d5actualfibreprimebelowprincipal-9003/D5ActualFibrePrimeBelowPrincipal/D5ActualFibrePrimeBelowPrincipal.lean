import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A prime below a nonunit principal ideal cannot strictly sit
between zero and that ideal while avoiding its generator. The same
lemma applies to the literal two-variable polynomial rings used in
the old residue fibre proofs. This is just the mixed-prime-chain
step, not yet the full polynomial dimension bound. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u

theorem actualPrime_eq_bot_below_principal_avoiding_generator
    {A : Type u} [CommRing A] [WfDvdMonoid A]
    {P : Ideal A} (prime : P.IsPrime) {a : A}
    (nonunit : ¬ IsUnit a) (bound : P ≤ Ideal.span ({a} : Set A)) (avoid : a ∉ P) :
    P = ⊥ := by
  have zero (x : A) : x ∈ P → x = 0 := by
    refine (wellFounded_dvdNotUnit (α := A)).induction (C := fun y => y ∈ P → y = 0) x ?_
    intro y ih hy
    by_contra hne
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (bound hy)
    have hzP : z ∈ P := (prime.mem_or_mem (show a * z ∈ P from hz ▸ hy)).resolve_left avoid
    have hz0 : z ≠ 0 := by
      intro eq
      exact hne (by rw [hz, eq, mul_zero])
    have step : DvdNotUnit z y := ⟨hz0, a, nonunit, hz.trans (mul_comm a z)⟩
    exact hz0 (ih z step hzP)
  refine le_antisymm ?_ bot_le
  intro x hx
  exact Ideal.mem_bot.mpr (zero x hx)

theorem actualFibreBoolPolynomial_prime_eq_bot_below_principal
    {F : Type u} [Field F] {P : Ideal (MvPolynomial Bool F)} (prime : P.IsPrime)
    {a : MvPolynomial Bool F} (nonunit : ¬ IsUnit a)
    (bound : P ≤ Ideal.span ({a} : Set (MvPolynomial Bool F))) (avoid : a ∉ P) :
    P = ⊥ := by
  letI : IsPrincipalIdealRing F := (Field.toIsField F).isPrincipalIdealRing
  letI : IsNoetherianRing F := PrincipalIdealRing.isNoetherianRing
  letI : IsNoetherianRing (MvPolynomial Bool F) := MvPolynomial.isNoetherianRing
  letI : WfDvdMonoid (MvPolynomial Bool F) := IsNoetherianRing.wfDvdMonoid
  exact actualPrime_eq_bot_below_principal_avoiding_generator prime nonunit bound avoid

#print axioms actualPrime_eq_bot_below_principal_avoiding_generator
#print axioms actualFibreBoolPolynomial_prime_eq_bot_below_principal
end HigherReconstruction.D5Contact.Formal.Geometry.Height
