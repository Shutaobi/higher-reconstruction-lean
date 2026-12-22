import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorNullBoundary31

/-! The same chosen Borel cell is retained in the strict sector. Only
points in its own closure on the actual coordinate corner boundary
are added. In particular, taking the whole closure of a chart cell
does not stand in for disjointifying its original interior image. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

variable {b n : ℕ}

def cf31A8CornerLiftCell31 (C : Finset (Slot b n)) (s : Set (Chart ℝ b n)) :
    Set (Chart ℝ b n) :=
  s ∪ (closure s ∩ (cf31A8CornerSector C \ cf31A8CornerStrict C))

theorem cf31A8CornerLiftCell_spec31
    (C : Finset (Slot b n)) (s K : Set (Chart ℝ b n))
    (hs : MeasurableSet s) (hsK : s ⊆ K) (hK : IsCompact K)
    (hstrict : s ⊆ cf31A8CornerStrict C) :
    MeasurableSet (cf31A8CornerLiftCell31 C s) ∧
      cf31A8CornerLiftCell31 C s ⊆ K ∧
      cf31A8CornerLiftCell31 C s ⊆ cf31A8CornerSector C ∧
      cf31A8CornerLiftCell31 C s ∩ cf31A8CornerStrict C = s := by
  have hclose : closure s ⊆ K := closure_minimal hsK hK.isClosed
  refine ⟨hs.union (isClosed_closure.measurableSet.inter
    ((cf31A8CornerSector_closed C).measurableSet.diff
      (cf31A8CornerStrict_open C).measurableSet)), ?_, ?_, ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · exact hsK hy
    · exact hclose hy.1
  · intro y hy
    rcases hy with hy | hy
    · exact cf31A8CornerStrict_subset_sector C (hstrict hy)
    · exact hy.2.1
  · ext y
    constructor
    · rintro ⟨hy | hy, ht⟩
      · exact hy
      · exact False.elim (hy.2.2 ht)
    · intro hy
      exact ⟨Or.inl hy, hstrict hy⟩

theorem cf31A8CornerLiftCell_integral31
    (C : Finset (Slot b n)) (s K : Set (Chart ℝ b n)) (a : Chart ℝ b n → ℝ)
    (hs : MeasurableSet s) (hsK : s ⊆ K) (hK : IsCompact K)
    (hstrict : s ⊆ cf31A8CornerStrict C) :
    (∫ y in cf31A8CornerLiftCell31 C s, a y ∂(actualRealSlotVolume31 b n)) =
      ∫ y in s, a y ∂(actualRealSlotVolume31 b n) := by
  obtain ⟨_, _, hS, hT⟩ := cf31A8CornerLiftCell_spec31 C s K hs hsK hK hstrict
  have hclosed : cf31A8CornerLiftCell31 C s ∩ cf31A8CornerSector C =
      cf31A8CornerLiftCell31 C s := Set.inter_eq_left.2 hS
  have h := cf31A8CornerSector_signedIntegral_interior31 C (cf31A8CornerLiftCell31 C s) a
  rw [hclosed, hT] at h
  exact h

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerLiftCell_spec31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerLiftCell_integral31
