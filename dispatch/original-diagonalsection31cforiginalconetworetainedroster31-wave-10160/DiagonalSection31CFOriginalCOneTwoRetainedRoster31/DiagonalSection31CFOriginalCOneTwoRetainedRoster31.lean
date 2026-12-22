import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoFixedPairFactors31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoInvariantTriples31
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-! Exhaustion of the actual retained subsets on the four native labels.
No geometric or phase equality is decided here. Besides the whole
factor, the two invariant triples, and the two fixed pairs, a retained
set either lies in an invariant triple with a cross pair, or contains
both ground labels. The latter case is the literal remaining type of
triple and contains an aerial/reflected label. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoRetainedRoster31 :
    ∀ S : Finset (CFDoubleLabels31 0 2), 1 < S.card →
      S = Finset.univ ∨
      S = (cf31ARRTWPairSubset31 cf31COneTwoVerticalPair31).val ∨
      S = (cf31ARRTWPairSubset31 cf31COneTwoGroundPair31).val ∨
      (∃ j : Fin 2, S ⊆ (cf31COneTwoTriple31 j).val ∧
        cf31COneTwoGround31 j ∈ S ∧
        (cf31COneTwoUpper31 ∈ S ∨ cf31COneTwoLower31 ∈ S)) ∨
      (cf31COneTwoGround31 0 ∈ S ∧ cf31COneTwoGround31 1 ∈ S ∧
        (cf31COneTwoUpper31 ∈ S ∨ cf31COneTwoLower31 ∈ S)) := by
  intro S
  fin_cases S <;> intro hcard <;>
    first
    | exfalso; exact (by decide : ¬ _) hcard
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr (Or.inl (by decide)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))

#print axioms cf31COneTwoRetainedRoster31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
