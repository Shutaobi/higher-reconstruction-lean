import HigherReconstruction.PeifferIsolatedSupport

/-!
# A prime-complement localization is local; no additional localization import
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {T : Type u} [CommRing T] [IsDomain T]

theorem localPrime (P : Ideal T) [P.IsPrime] (D : Type u) [CommRing D] [Algebra T D]
    [IsLocalization P.primeCompl D] : IsLocalRing D := by
  letI : Nontrivial D :=
    Function.Injective.nontrivial (IsLocalization.injective D P.primeCompl_le_nonZeroDivisors)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro y
  obtain ⟨⟨a,s⟩,e⟩ := IsLocalizedModule.surj P.primeCompl (Algebra.linearMap T D) y
  have H : algebraMap T D (s:T) * y = algebraMap T D a := by
    rw [←Algebra.smul_def]
    exact e
  by_cases ha : a ∈ P
  · right
    have hs : (s:T) - a ∉ P := by
      intro z
      have h := P.add_mem z ha
      rw [sub_add_cancel] at h
      exact s.property h
    apply isUnit_of_mul_isUnit_right (x := algebraMap T D (s:T))
    rw [mul_sub,mul_one,H,←map_sub]
    exact IsLocalization.map_units D (⟨(s:T)-a,hs⟩ : P.primeCompl)
  · left
    apply isUnit_of_mul_isUnit_right (x := algebraMap T D (s:T))
    rw [H]
    exact IsLocalization.map_units D (⟨a,ha⟩ : P.primeCompl)

#print axioms localPrime
end HigherReconstruction.FiniteQuotient.Recognition
