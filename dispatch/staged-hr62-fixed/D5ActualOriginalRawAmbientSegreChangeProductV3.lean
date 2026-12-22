import D5ActualOriginalRawAmbientSegreBoxRead

/-! The marked Segre ratio law on the original frame labels.
The change is read once in each slot; a switched slot multiplies
its partner to one, while an unchanged slot is read identically. -/
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open HROriginalRawAmbientFiveFlip

def originalRawSegreProductBy {M : Type*} [CommMonoid M]
    (r : Option (Fin 4) → M) (a : RawOriginalProjectiveFrame) (c : OriginalRawSegreKey) : M :=
  ∏ j ∈ originalRawSegreDifference a c, r j

theorem originalRawSegreProductBy_change {M : Type*} [CommMonoid M]
    (a b : RawOriginalProjectiveFrame) (c : OriginalRawSegreKey)
    (left right : Option (Fin 4) → M)
    (fixed : ∀ j, frameMarks a j = frameMarks b j → right j = left j)
    (inverse : ∀ j, frameMarks a j ≠ frameMarks b j → left j * right j = 1) :
    originalRawSegreProductBy left a (frameMarks b) * originalRawSegreProductBy right b c =
      originalRawSegreProductBy left a c := by
  simp only [originalRawSegreProductBy, originalRawSegreDifference, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hab : frameMarks a i = frameMarks b i
  · simp [hab, fixed i hab]
  · by_cases hbc : frameMarks b i = c i
    · have hac : frameMarks a i ≠ c i := fun h => hab (h.trans hbc.symm)
      rw [if_pos hab, if_neg (not_not_intro hbc), if_pos hac, mul_one]
    · have hac : frameMarks a i = c i := by
        cases ha : frameMarks a i <;> cases hb : frameMarks b i <;> cases hc : c i <;> simp_all
      rw [if_pos hab, if_pos hbc, if_neg (not_not_intro hac), inverse i hab]

#print axioms originalRawSegreProductBy_change

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
