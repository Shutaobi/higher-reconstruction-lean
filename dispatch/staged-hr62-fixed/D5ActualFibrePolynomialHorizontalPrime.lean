import D5ActualFibrePolynomialFractionLocalization
import D5ActualFibreFieldPolynomialPrincipal
import Mathlib.RingTheory.Localization.Ideal

/-! Strict comparable polynomial primes contracting to zero:
the lower prime is zero. The proof localizes precisely the
coefficient constants and uses the native residue-field PID. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open Polynomial
universe u

theorem actualPolynomial_horizontal_prime_eq_bot_of_lt
    {A : Type u} [CommRing A] [IsDomain A]
    {P T : Ideal (Polynomial A)} (hp : P.IsPrime) (ht : T.IsPrime)
    (hpC : P.comap C = ⊥) (htC : T.comap C = ⊥) (strict : P < T) :
    P = ⊥ := by
  let B := Polynomial (FractionRing A)
  let M := actualFibrePolynomialFractionDenominators A
  letI : Algebra (Polynomial A) B := (actualFibrePolynomialFractionMap A).toAlgebra
  letI : IsLocalization M B := actualFibrePolynomialFraction_isLocalization A
  letI : IsPrincipalIdealRing B := actualFibreFieldPolynomial_isPrincipalIdealRing (FractionRing A)
  let f := algebraMap (Polynomial A) B
  have disj (I : Ideal (Polynomial A)) (hI : I.comap C = ⊥) :
      Disjoint (M : Set (Polynomial A)) (I : Set (Polynomial A)) := by
    apply Set.disjoint_left.mpr
    intro x hx hxI
    obtain ⟨a,ha,eq⟩ := hx
    have hC : a ∈ I.comap C := by
      change C a ∈ I
      rw [eq]
      exact hxI
    have hbot : a ∈ (⊥ : Ideal A) := hI ▸ hC
    exact nonZeroDivisors.ne_zero ha (Ideal.mem_bot.mp hbot)
  have compP : (P.map f).comap f = P :=
    IsLocalization.comap_map_of_isPrime_disjoint M B P hp (disj P hpC)
  have compT : (T.map f).comap f = T :=
    IsLocalization.comap_map_of_isPrime_disjoint M B T ht (disj T htC)
  by_cases zero : P.map f = ⊥
  · have fi : Function.Injective f := actualFibrePolynomialFractionMap_injective A
    rw [← compP, zero, Ideal.comap_bot_of_injective f fi]
  · letI : (P.map f).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M B P hp (disj P hpC)
    have prT : (T.map f).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M B T ht (disj T htC)
    have maxP : (P.map f).IsMaximal := Ideal.IsPrime.to_maximal_ideal zero
    have eq : P.map f = T.map f := maxP.eq_of_le prT.ne_top (Ideal.map_mono strict.le)
    have eqPT : P = T := compP.symm.trans ((congrArg (Ideal.comap f) eq).trans compT)
    exact (strict.ne eqPT).elim

#print axioms actualPolynomial_horizontal_prime_eq_bot_of_lt
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
