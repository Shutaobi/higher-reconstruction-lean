import D5ActualOriginalCechAnchoredSectionLifts
import D5ActualOriginalCechSectionMapsOpenNaturality
import D5ActualOriginalFirstOrderedAtlas

/-! Closed sections of the original augmented coefficient sheaf
sequence lift near every point, on a literal intersection of
the test open with an original chart. This is local, not a
claim that global sections are exact or acyclic. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

private theorem nativeD5OriginalCech_anchor_at (p : literalSixChartScheme K) :
    ∃ a : Fin 6, p ∈ nativeD5OriginalSixOrderedAtlas K a := by
  have cover : p ∈ (⨆ a : Fin 6, nativeD5OriginalSixOrderedAtlas K a) := by
    simp [nativeD5OriginalSixOrderedAtlas_cover K]
  exact TopologicalSpace.Opens.mem_iSup.mp cover

theorem nativeD5OriginalCech_local_degreeZeroLiftAt
    (p : literalSixChartScheme K) (hp : p ∈ V)
    (c : NativeD5OriginalCechSectionSlots K T V 0)
    (closed : nativeD5OriginalCechSectionDifferential K T V 0 c = 0) :
    ∃ a : Fin 6, let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
      p ∈ W ∧ ∃ x : chartSections W T,
        nativeD5OriginalCechSectionAugmentation K T W x =
          nativeD5OriginalCechSectionOpenRestriction K T (inf_le_left : W ≤ V) 0 c := by
  obtain ⟨a, ha⟩ := nativeD5OriginalCech_anchor_at K p
  let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
  let wv : W ≤ V := inf_le_left
  let wa : W ≤ nativeD5OriginalSixOrderedAtlas K a := inf_le_right
  let z := nativeD5OriginalCechSectionOpenRestriction K T wv 0 c
  have closedW : nativeD5OriginalCechSectionDifferential K T W 0 z = 0 :=
    (nativeD5OriginalCechSectionDifferential_openRestriction K T wv 0 c).symm.trans
      (by rw [closed, map_zero])
  exact ⟨a, ⟨hp, ha⟩, nativeD5OriginalCechAnchorH_zero K T W a wa z,
    nativeD5OriginalCechAnchored_degreeZero_lift K T W a wa z closedW⟩

theorem nativeD5OriginalCech_local_positiveLiftAt
    (p : literalSixChartScheme K) (hp : p ∈ V)
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T V (n + 1))
    (closed : nativeD5OriginalCechSectionDifferential K T V (n + 1) c = 0) :
    ∃ a : Fin 6, let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
      p ∈ W ∧ ∃ x : NativeD5OriginalCechSectionSlots K T W n,
        nativeD5OriginalCechSectionDifferential K T W n x =
          nativeD5OriginalCechSectionOpenRestriction K T (inf_le_left : W ≤ V) (n + 1) c := by
  obtain ⟨a, ha⟩ := nativeD5OriginalCech_anchor_at K p
  let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
  let wv : W ≤ V := inf_le_left
  let wa : W ≤ nativeD5OriginalSixOrderedAtlas K a := inf_le_right
  let z := nativeD5OriginalCechSectionOpenRestriction K T wv (n + 1) c
  have closedW : nativeD5OriginalCechSectionDifferential K T W (n + 1) z = 0 :=
    (nativeD5OriginalCechSectionDifferential_openRestriction K T wv (n + 1) c).symm.trans
      (by rw [closed, map_zero])
  exact ⟨a, ⟨hp, ha⟩, nativeD5OriginalCechAnchorH_positive K T W a wa n z,
    nativeD5OriginalCechAnchored_positive_lift K T W a wa n z closedW⟩

#print axioms nativeD5OriginalCech_local_degreeZeroLiftAt
#print axioms nativeD5OriginalCech_local_positiveLiftAt
end HigherReconstruction.D5ActualAffine
end
