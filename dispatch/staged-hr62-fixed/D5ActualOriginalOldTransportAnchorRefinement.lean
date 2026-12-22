import D5ActualOriginalOldTransportAnchorCover

/-! Shrink a genuine old open around an old point to the inverse
image of a genuine subopen of a native anchor. The result stays
inside the supplied old open and keeps the same point. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldTransportAnchorRefinement
    (x : independentOldRawScheme K) (L : (independentOldRawScheme K).Opens) (hx : x ∈ L) :
    ∃ (V : (literalSixChartScheme K).Opens) (a : Fin 6),
      V ≤ nativeD5OriginalSixOrderedAtlas K a ∧
        x ∈ nativeD5OriginalOldOpenOfNative K V ∧ nativeD5OriginalOldOpenOfNative K V ≤ L := by
  obtain ⟨a, ha⟩ := nativeD5OriginalOldTransportAnchorCover K x
  let A := nativeD5OriginalSixOrderedAtlas K a
  let W := L ⊓ nativeD5OriginalOldOpenOfNative K A
  let V := nativeD5OriginalNativeOpenOfOld K W
  have e : nativeD5OriginalOldOpenOfNative K V = W :=
    nativeD5OriginalOldOpenOfNative_nativeOpenOfOld K W
  have hV : V ≤ A := calc
    _ ≤ nativeD5OriginalNativeOpenOfOld K (nativeD5OriginalOldOpenOfNative K A) :=
      nativeD5OriginalNativeOpenOfOld_mono K (show W ≤ _ from inf_le_right)
    _ = A := nativeD5OriginalNativeOpenOfOld_oldOpenOfNative K A
  have h : x ∈ W := ⟨hx, ha⟩
  exact ⟨V, a, hV, e.symm ▸ h, e.le.trans inf_le_left⟩

#print axioms nativeD5OriginalOldTransportAnchorRefinement
end HigherReconstruction.D5ActualAffine
end
