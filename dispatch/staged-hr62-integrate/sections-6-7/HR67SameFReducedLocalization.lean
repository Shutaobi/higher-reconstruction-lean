import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic

/-! A localization of a reduced ring is reduced. The proof uses the
literal map of the radical of the zero ideal. -/
namespace HigherReconstruction.D5ActualAffine
universe u v

theorem nativeSameFIsReduced_of_isLocalization
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced A] (M : Submonoid A) [IsLocalization M B] :
    IsReduced B := by
  have hA : nilradical A = (⊥ : Ideal A) := by
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [nilradical, Ideal.zero_eq_bot] at hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    have hx' : IsNilpotent x := ⟨n, (Submodule.mem_bot A).mp hn⟩
    exact (Submodule.mem_bot A).mpr hx'.eq_zero
  have hmap : (nilradical A).map (algebraMap A B) = nilradical B := by
    calc
      _ = ((⊥ : Ideal A).radical).map (algebraMap A B) := by rw [nilradical, Ideal.zero_eq_bot]
      _ = ((⊥ : Ideal A).map (algebraMap A B)).radical :=
        IsLocalization.map_radical M B (⊥ : Ideal A)
      _ = _ := by rw [Ideal.map_bot, nilradical, Ideal.zero_eq_bot]
  have hB : nilradical B = (⊥ : Ideal B) := by rw [← hmap, hA, Ideal.map_bot]
  constructor
  intro x hx
  obtain ⟨n, hn⟩ := hx
  have hx' : x ∈ nilradical B := by
    rw [nilradical, Ideal.zero_eq_bot]
    exact Ideal.mem_radical_iff.mpr ⟨n, (Submodule.mem_bot B).mpr hn⟩
  exact (Submodule.mem_bot B).mp (hB ▸ hx')

#print axioms nativeSameFIsReduced_of_isLocalization
end HigherReconstruction.D5ActualAffine
