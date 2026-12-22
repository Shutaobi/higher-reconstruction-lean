import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-! At a maximal ideal J, the ordinary adic quotient A/J^n is the
same labelled finite jet as the n-th maximal-ideal quotient of the
actual local ring A_J.  This is the finite-level comparison behind
completion at the geometric point, with the same original reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
universe u
variable {A : Type u} [CommRing A] (J : Ideal A) [J.IsMaximal]

local instance tensorPointMax_prime : J.IsPrime := (show J.IsMaximal from inferInstance).isPrime

theorem maximalPowerQuotient_denominator_isUnit (n : ℕ) {x : A} (hx : x ∉ J) :
    IsUnit (Ideal.Quotient.mk (J^n) x) := by
  obtain ⟨y, z, hz, he⟩ := (show J.IsMaximal from inferInstance).exists_inv hx
  let q := Ideal.Quotient.mk (J^n)
  have hnil : IsNilpotent (q z) := by
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hz n)
  have hprod : q y * q x = 1 - q z := by
    apply eq_sub_of_add_eq
    simpa only [map_add, map_mul, map_one] using congrArg q he
  obtain ⟨u, hu⟩ := (show IsUnit (q y * q x) from hprod.symm ▸ hnil.isUnit_one_sub)
  have hunit : q x * (q y * (↑u⁻¹ : A ⧸ J^n)) = 1 := by
    calc
      _ = (q y * q x) * (↑u⁻¹ : A ⧸ J^n) := by ac_rfl
      _ = (u : A ⧸ J^n) * (↑u⁻¹ : A ⧸ J^n) := congrArg (fun w => w * (↑u⁻¹ : A ⧸ J^n)) hu.symm
      _ = 1 := u.val_inv
  exact ⟨⟨q x, q y * (↑u⁻¹ : A ⧸ J^n), hunit, (mul_comm _ _).trans hunit⟩, rfl⟩

abbrev MaximalPointLocalJet (n : ℕ) :=
  Localization.AtPrime J ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime J))^n

def maximalPointLocalJetRead (n : ℕ) :
    A ⧸ J^n →+* MaximalPointLocalJet J n :=
  Ideal.Quotient.lift (J^n)
    ((Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime J))^n)).comp
      (algebraMap A (Localization.AtPrime J))) (by
        intro x hx
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        have h := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime J)) hx
        rwa [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at h)

def maximalPointLocalJetAlgebra (n : ℕ) :
    Algebra (A ⧸ J^n) (MaximalPointLocalJet J n) :=
  (maximalPointLocalJetRead J n).toAlgebra

private theorem maximalPointLocalJet_isLocalization (n : ℕ) :
    letI := maximalPointLocalJetAlgebra J n
    IsLocalization (J.primeCompl.map (Ideal.Quotient.mk (J^n))) (MaximalPointLocalJet J n) := by
  letI := maximalPointLocalJetAlgebra J n
  let f := Ideal.Quotient.mk (J^n)
  let g := Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime J))^n)
  have hcomm : g.comp (algebraMap A (Localization.AtPrime J)) =
      (algebraMap (A ⧸ J^n) (MaximalPointLocalJet J n)).comp f := by
    ext x
    rfl
  have hk : RingHom.ker g ≤ Ideal.map (algebraMap A (Localization.AtPrime J)) (RingHom.ker f) := by
    change RingHom.ker (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime J))^n)) ≤
      Ideal.map (algebraMap A (Localization.AtPrime J)) (RingHom.ker (Ideal.Quotient.mk (J^n)))
    rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  exact IsLocalization.of_surjective (M := J.primeCompl) (S := Localization.AtPrime J)
    f Ideal.Quotient.mk_surjective g Ideal.Quotient.mk_surjective hcomm hk

private theorem maximalPointLocalJet_units (n : ℕ) :
    J.primeCompl.map (Ideal.Quotient.mk (J^n)) ≤ IsUnit.submonoid (A ⧸ J^n) := by
  rintro b ⟨a, ha, rfl⟩
  exact maximalPowerQuotient_denominator_isUnit J n ha

def maximalPointLocalJetEquiv (n : ℕ) : (A ⧸ J^n) ≃+* MaximalPointLocalJet J n := by
  letI := maximalPointLocalJetAlgebra J n
  letI := maximalPointLocalJet_isLocalization J n
  exact (IsLocalization.atUnits (S := MaximalPointLocalJet J n) (A ⧸ J^n)
    (J.primeCompl.map (Ideal.Quotient.mk (J^n))) (maximalPointLocalJet_units J n)).toRingEquiv

theorem maximalPointLocalJetEquiv_read (n : ℕ) (a : A) :
    maximalPointLocalJetEquiv J n (Ideal.Quotient.mk (J^n) a) =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime J))^n)
        (algebraMap A (Localization.AtPrime J) a) := by
  letI := maximalPointLocalJetAlgebra J n
  letI := maximalPointLocalJet_isLocalization J n
  exact (IsLocalization.atUnits (S := MaximalPointLocalJet J n) (A ⧸ J^n)
    (J.primeCompl.map (Ideal.Quotient.mk (J^n))) (maximalPointLocalJet_units J n)).commutes (Ideal.Quotient.mk (J^n) a)

#print axioms maximalPowerQuotient_denominator_isUnit
#print axioms maximalPointLocalJetEquiv
#print axioms maximalPointLocalJetEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
