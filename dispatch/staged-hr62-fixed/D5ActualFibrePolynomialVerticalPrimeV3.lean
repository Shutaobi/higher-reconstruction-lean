import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Basic
import D5ActualFibreFieldPolynomialPrincipal

/-! Strict comparable polynomial primes above a fixed maximal
coefficient ideal: the lower prime is the extension of that
maximal ideal. The proof uses the actual polynomial map to the
residue polynomial ring and the PID theorem over its field. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u

theorem actualPolynomial_vertical_prime_eq_map_of_lt
    {R : Type u} [CommRing R] {Q : Ideal R} (maxQ : Q.IsMaximal)
    {P T : Ideal (Polynomial R)} (primeP : P.IsPrime) (primeT : T.IsPrime)
    (over : Q ≤ P.comap Polynomial.C) (strict : P < T) :
    P = Q.map Polynomial.C := by
  letI : Q.IsMaximal := maxQ
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  letI : IsPrincipalIdealRing (Polynomial (R ⧸ Q)) :=
    actualFibreFieldPolynomial_isPrincipalIdealRing (R ⧸ Q)
  let q : Polynomial R →+* Polynomial (R ⧸ Q) :=
    Polynomial.mapRingHom (Ideal.Quotient.mk Q)
  have onto : Function.Surjective q := by
    change Function.Surjective (Polynomial.map (Ideal.Quotient.mk Q))
    exact Polynomial.map_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
  have kernel : RingHom.ker q = Q.map Polynomial.C := by
    change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk Q)) = Q.map Polynomial.C
    have hk : RingHom.ker (Ideal.Quotient.mk Q) = Q := by
      ext x
      rw [RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [Polynomial.ker_mapRingHom, hk]
  have inP : RingHom.ker q ≤ P := kernel.symm ▸ Ideal.map_le_iff_le_comap.mpr over
  have inT : RingHom.ker q ≤ T := inP.trans strict.le
  have comapP : (P.map q).comap q = P := by
    rw [Ideal.comap_map_of_surjective q onto, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr inP]
  have comapT : (T.map q).comap q = T := by
    rw [Ideal.comap_map_of_surjective q onto, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr inT]
  by_cases zero : P.map q = ⊥
  · have hk : P = RingHom.ker q := by
      rw [← comapP, zero, RingHom.ker_eq_comap_bot]
    exact hk.trans kernel
  · letI : P.IsPrime := primeP
    letI : T.IsPrime := primeT
    letI : (P.map q).IsPrime := Ideal.map_isPrime_of_surjective onto inP
    have topT : (T.map q).IsPrime := Ideal.map_isPrime_of_surjective onto inT
    have m : (P.map q).IsMaximal := IsPrime.to_maximal_ideal zero
    have eq : P.map q = T.map q := m.eq_of_le topT.ne_top (Ideal.map_mono strict.le)
    have absurdEq : P = T :=
      comapP.symm.trans ((congrArg (Ideal.comap q) eq).trans comapT)
    exact (strict.ne absurdEq).elim

#print axioms actualPolynomial_vertical_prime_eq_map_of_lt
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
