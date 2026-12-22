import D5GeoKMOriginalResidualAmbientTriple

/-! On a single true larger ambient localization, flipping a
projective ratio twice cancels. Composition flips precisely the
symmetric difference, with no monotonicity assumption on the frames. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal
universe u
variable (K : Type u) [Field K]

def switchXor (L M : Finset (Fin 4)) : Finset (Fin 4) :=
  (L \ M) ∪ (M \ L)

theorem mem_switchXor (L M : Finset (Fin 4)) (j : Fin 4) :
    j ∈ switchXor L M ↔ (j ∈ L ∧ j ∉ M) ∨ (j ∈ M ∧ j ∉ L) := by
  simp only [switchXor, Finset.mem_union, Finset.mem_sdiff]

theorem partialAmbientSwitch_xor_comp (J L M : Finset (Fin 4)) (hL : L ⊆ J) :
    (partialAmbientSwitch K J M).comp (partialAmbientSwitch K J L) =
      partialAmbientSwitch K J (switchXor L M) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change partialAmbientSwitch K J M (partialAmbientSwitch K J L (ambientOpen K J (MvPolynomial.C a))) =
      partialAmbientSwitch K J (switchXor L M) (ambientOpen K J (MvPolynomial.C a))
    rw [partialAmbientSwitch_C, partialAmbientSwitch_C, partialAmbientSwitch_C]
  · intro j
    change partialAmbientSwitch K J M (partialAmbientSwitch K J L (ratioCoordinate K J j)) =
      partialAmbientSwitch K J (switchXor L M) (ratioCoordinate K J j)
    rw [partialAmbientSwitch_ratio K J L j, partiallySwitchedCoordinate,
      partialAmbientSwitch_ratio K J (switchXor L M) j, partiallySwitchedCoordinate]
    by_cases hl : j ∈ L
    · rw [if_pos hl, partialAmbientSwitch_inverse K J M j (hL hl)]
      by_cases hm : j ∈ M
      · have hx : j ∉ switchXor L M := by simp [mem_switchXor, hl, hm]
        rw [if_pos hm, if_neg hx]
      · have hx : j ∈ switchXor L M := (mem_switchXor L M j).mpr (Or.inl ⟨hl, hm⟩)
        rw [if_neg hm, if_pos hx]
    · rw [if_neg hl, partialAmbientSwitch_ratio, partiallySwitchedCoordinate]
      by_cases hm : j ∈ M
      · have hx : j ∈ switchXor L M := (mem_switchXor L M j).mpr (Or.inr ⟨hm, hl⟩)
        rw [if_pos hm, if_pos hx]
      · have hx : j ∉ switchXor L M := by simp [mem_switchXor, hl, hm]
        rw [if_neg hm, if_neg hx]

private theorem partialAmbientSwitch_empty (J : Finset (Fin 4)) :
    partialAmbientSwitch K J ∅ = RingHom.id (AmbientOverlap K J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    exact partialAmbientSwitch_C K J ∅ a
  · intro j
    change partialAmbientSwitch K J ∅ (ratioCoordinate K J j) = ratioCoordinate K J j
    simp only [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, Finset.notMem_empty, if_false]

theorem partialAmbientSwitch_twice (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (partialAmbientSwitch K J L).comp (partialAmbientSwitch K J L) = RingHom.id (AmbientOverlap K J) := by
  rw [partialAmbientSwitch_xor_comp K J L L hL]
  have h : switchXor L L = ∅ := by simp [switchXor]
  rw [h, partialAmbientSwitch_empty]

def originalPartialAmbientSwitchEquiv (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    AmbientOverlap K J ≃+* AmbientOverlap K J :=
  RingEquiv.ofRingHom (partialAmbientSwitch K J L) (partialAmbientSwitch K J L)
    (partialAmbientSwitch_twice K J L hL) (partialAmbientSwitch_twice K J L hL)

#print axioms partialAmbientSwitch_xor_comp
#print axioms partialAmbientSwitch_twice
#print axioms originalPartialAmbientSwitchEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
