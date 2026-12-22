import D5GeoKMUniversalSixthActualAlternateFrameOpen
import D5GeoKMUniversalSixthActualOriginalAllFrameReadback

/-! Exactly which published raw u-frames meet the sixth chart's
V=0 complement, as an all-prime statement. The original four ratio
orders are (2,1,0,1), and the old standard frame is (0,0,0,1).
On that complement only the third slot can change, with no V inversion. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

theorem sixthActualAlternateVExponent_formula (flip : Fin 4 → Bool) :
    sixthActualAlternateVExponent flip =
      (if flip 0 = true then 2 else 0) +
        ((if flip 1 = true then 1 else 0) + (if flip 3 = true then 1 else 0)) := by
  change (∑ j : Fin 4, if flip j = true then actualSixthVExponent j else 0) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (if flip 0 = true then actualSixthVExponent 0 else 0) +
    ((if flip 1 = true then actualSixthVExponent 1 else 0) +
      ((if flip 2 = true then actualSixthVExponent 2 else 0) +
        ((if flip 3 = true then actualSixthVExponent 3 else 0) + 0))) = _
  obtain ⟨h0, h1, h2, h3⟩ := actualSixthVExponent_values
  simp only [h0, h1, h2, h3, ite_self, zero_add, add_zero]

/-- In the original raw coordinates these are precisely the two u
frames which contain the named sixth chart's V-zero locus. -/
def originalRawSixthBoundaryFrame (f : Fin 4 → Bool) : Prop :=
  f 0 = false ∧ f 1 = false ∧ f 3 = true

instance (f : Fin 4 → Bool) : Decidable (originalRawSixthBoundaryFrame f) :=
  inferInstanceAs (Decidable (f 0 = false ∧ f 1 = false ∧ f 3 = true))

theorem originalRawSixthBoundaryFrame_exponent_zero (f : Fin 4 → Bool) :
    sixthActualAlternateVExponent (actualSixthRelativeFrameFlip f) = 0 ↔ originalRawSixthBoundaryFrame f := by
  rw [sixthActualAlternateVExponent_formula]
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h3 : f 3 <;>
    simp [actualSixthRelativeFrameFlip, actualSixthStandardFrame, originalRawSixthBoundaryFrame, h0, h1, h3]

def originalRawSixthBoundaryFrameAt (b : Bool) (j : Fin 4) : Bool :=
  if j = 2 then b else actualSixthStandardFrame j

private theorem originalSixth_slot_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases hj with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem originalRawSixthBoundaryFrame_exact (f : Fin 4 → Bool) :
    originalRawSixthBoundaryFrame f ↔ ∃ b : Bool, f = originalRawSixthBoundaryFrameAt b := by
  constructor
  · rintro ⟨h0, h1, h3⟩
    refine ⟨f 2, ?_⟩
    funext j
    rcases originalSixth_slot_cases j with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · rfl
    · exact h3
  · rintro ⟨b, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

universe u
variable (K : Type u) [Field K] [CharZero K]

def originalRawUUPuNamedDen (f g : Fin 4 → Bool) : OldUPrincipal K :=
  sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip f) *
    sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip g)

theorem originalRawUUPuNamedDen_power (f g : Fin 4 → Bool) :
    ∃ w : (OldUPrincipal K)ˣ,
      originalRawUUPuNamedDen K f g = (oldUBaseToPu K (oldUV K)) ^
        (sixthActualAlternateVExponent (actualSixthRelativeFrameFlip f) +
          sixthActualAlternateVExponent (actualSixthRelativeFrameFlip g)) * ↑w := by
  let p := actualSixthRelativeFrameFlip f
  let q := actualSixthRelativeFrameFlip g
  obtain ⟨a, ha⟩ : ∃ a : (OldUPrincipal K)ˣ, sixthActualAlternateDenominator K p =
      (oldUBaseToPu K (oldUV K)) ^ sixthActualAlternateVExponent p * ↑a :=
    ⟨_, sixthActualAlternate_denominator_V_power K p⟩
  obtain ⟨b, hb⟩ : ∃ b : (OldUPrincipal K)ˣ, sixthActualAlternateDenominator K q =
      (oldUBaseToPu K (oldUV K)) ^ sixthActualAlternateVExponent q * ↑b :=
    ⟨_, sixthActualAlternate_denominator_V_power K q⟩
  refine ⟨a * b, ?_⟩
  change sixthActualAlternateDenominator K p * sixthActualAlternateDenominator K q =
    (oldUBaseToPu K (oldUV K)) ^ (sixthActualAlternateVExponent p + sixthActualAlternateVExponent q) * ↑(a * b)
  rw [ha, hb, pow_add, Units.val_mul]
  ac_rfl

theorem originalRawUUPuNamedDen_basicOpen (f g : Fin 4 → Bool) :
    PrimeSpectrum.basicOpen (originalRawUUPuNamedDen K f g) =
      if originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g then ⊤
      else PrimeSpectrum.basicOpen (oldUBaseToPu K (oldUV K)) := by
  simp only [originalRawUUPuNamedDen, PrimeSpectrum.basicOpen_mul, sixthActualAlternate_basicOpen,
    originalRawSixthBoundaryFrame_exponent_zero]
  by_cases hf : originalRawSixthBoundaryFrame f <;> by_cases hg : originalRawSixthBoundaryFrame g <;>
    simp [hf, hg]

theorem originalRawUUPuNamedDen_on_V_zero (f g : Fin 4 → Bool) (p : PrimeSpectrum (OldUPrincipal K))
    (hV : oldUBaseToPu K (oldUV K) ∈ p.asIdeal) :
    p ∈ PrimeSpectrum.basicOpen (originalRawUUPuNamedDen K f g) ↔
      originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g := by
  rw [originalRawUUPuNamedDen_basicOpen]
  by_cases h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g
  · simp [h]
  · simp [h, PrimeSpectrum.mem_basicOpen, hV]

#print axioms sixthActualAlternateVExponent_formula
#print axioms originalRawSixthBoundaryFrame_exponent_zero
#print axioms originalRawSixthBoundaryFrame_exact
#print axioms originalRawUUPuNamedDen_power
#print axioms originalRawUUPuNamedDen_basicOpen
#print axioms originalRawUUPuNamedDen_on_V_zero

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
