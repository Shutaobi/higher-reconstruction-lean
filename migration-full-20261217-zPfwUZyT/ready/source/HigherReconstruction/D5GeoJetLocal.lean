import HigherReconstruction.D5GeoRecognition
import Mathlib.RingTheory.Localization.Defs

/-!
# The same recognition works after localization

No assumption of flatness, exactness of completion, or coincidence of
the two completions is used. Strictness follows by clearing a denominator.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Jets
variable {A B : Type*} [CommRing A] [CommRing B]
  {I : Ideal A} {J : Ideal B} {q : A →+* B}

variable {P : Submonoid A} {L : Type*} [CommRing L] [Algebra A L]
  [IsLocalization P L] (h : Recognizes I J q) (g : L →+* B)
  (hg : ∀ a, g (algebraMap A L a) = q a)

include P h hg in
theorem localize : Recognizes (I.map (algebraMap A L)) J g := by
  constructor
  · intro n x
    rw [← Ideal.map_pow]
    constructor
    · intro hx
      obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj P x
      change x * algebraMap A L s = algebraMap A L a at he
      rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units L s),he]
      apply Ideal.mem_map_of_mem
      rw [← h.strict,← hg,← he,map_mul]
      exact Ideal.mul_mem_right _ _ hx
    · intro hx
      have hle : (I^n).map (algebraMap A L) ≤ (J^n).comap g := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change g (algebraMap A L a) ∈ J^n
        rw [hg,h.strict]
        exact ha
      exact hle hx
  · intro n b
    obtain ⟨a,ha⟩ := h.dense n b
    exact ⟨algebraMap A L a,by rwa [hg]⟩

end Jets

end HigherReconstruction.D5Contact.Formal.Geometry
