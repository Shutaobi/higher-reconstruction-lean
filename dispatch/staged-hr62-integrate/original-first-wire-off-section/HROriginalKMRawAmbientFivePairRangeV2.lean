import HROriginalKMRawAmbientFiveFlip
import HROriginalKMOriginalRawAmbientGlue

/-! Exact pair-domain formula in the original 32 native charts:
another projective frame is defined precisely where every actually
changed one of the five original marked ratios is invertible. -/
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalRawAmbientFiveFlip W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientRefinement
open HROriginalKMOriginalRawAmbientDescriptors
universe u
variable (K : Type u) [Field K]
local instance rawFactorRangeWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private theorem rawResidual_basicOpen_slots (J : Finset (Fin 4)) (x : PrimeSpectrum (FirstOriginalReciprocalRawFour K)) :
    x ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J) ↔
      ∀ j ∈ J, x ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K (some j)) := by
  change x ∈ PrimeSpectrum.basicOpen (∏ j ∈ J, (MvPolynomial.X j : FirstOriginalReciprocalRawFour K)) ↔ _
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (_ ∧ _) ↔ _
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Finset.mem_insert.mp hk with e | h
      · subst k
        exact h₁
      · exact (ih.mp h₂) k h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _), ih.mpr (fun k hk => h k (Finset.mem_insert_of_mem hk))⟩

theorem literalOriginalAmbientPair_range_slots (a b : RawOriginalProjectiveFrame)
    (x : rawAmbientAffineSpec K) :
    x ∈ Set.range (originalRawAmbientPairIncl K a b).base ↔
      ∀ j, frameMarks a j = frameMarks b j ∨ x ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K j) := by
  classical
  change x ∈ Set.range (rawAmbientExactIncl K (originalVFrameDiff a.residual b.residual)
      (decide (a.firstV ≠ b.firstV))).base ↔ _
  rw [rawAmbientExactIncl_mem, rawResidual_basicOpen_slots]
  constructor
  · rintro ⟨hr, hfirst⟩ j
    by_cases h : frameMarks a j = frameMarks b j
    · exact Or.inl h
    · right
      cases j with
      | none =>
        exact hfirst (decide_eq_true h)
      | some j =>
        exact hr j ((originalVFrameDiff_mem a.residual b.residual j).mpr h)
  · intro h
    constructor
    · intro j hj
      exact (h (some j)).resolve_left ((originalVFrameDiff_mem a.residual b.residual j).mp hj)
    · intro he
      exact (h none).resolve_left (of_decide_eq_true he)

#print axioms literalOriginalAmbientPair_range_slots

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
