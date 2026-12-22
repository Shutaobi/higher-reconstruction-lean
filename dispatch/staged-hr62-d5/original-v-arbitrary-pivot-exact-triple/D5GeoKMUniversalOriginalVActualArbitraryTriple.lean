import D5GeoKMOriginalResidualAmbientFlipXor
import D5GeoKMUniversalVFrameActualPivotGraphFlip
import D5GeoKMOriginalResidualGraphTriple
import D5GeoKMLocalizedActualGraphCut

/-! The triangle of an arbitrary original v frame and two named
ordered pivots commutes on the same genuine common ambient
localization and on its literal affine kernel cut. Earlier disjoint
interval cocycles do not cover this case: one slot can be flipped
twice and must cancel. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient
universe u

private def frameDifference (a b : Fin 4 → Bool) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => a j ≠ b j)

private theorem boolDifference_xor :
    ∀ a b c : Bool, ((a ≠ b ∧ ¬ (b ≠ c)) ∨ (b ≠ c ∧ ¬ (a ≠ b))) ↔ a ≠ c := by
  decide

private theorem frameDifference_xor (a b c : Fin 4 → Bool) :
    switchXor (frameDifference a b) (frameDifference b c) = frameDifference a c := by
  apply Finset.ext
  intro j
  simp only [mem_switchXor, frameDifference, Finset.mem_filter, Finset.mem_univ, true_and]
  exact boolDifference_xor (a j) (b j) (c j)

private theorem namedFrameDifference (r s : Fin 5) (hrs : r ≤ s) :
    frameDifference (actualOriginalVFrameOfPivot r) (actualOriginalVFrameOfPivot s) =
      changingSlots r s := by
  apply Finset.ext
  intro j
  simp only [frameDifference, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_changingSlots, actualOriginalVFrameOfPivot]
  by_cases hr : j.castSucc < r
  · have hs : j.castSucc < s := lt_of_lt_of_le hr hrs
    simp [hr, hs, not_le_of_gt hr]
  · simp [hr, le_of_not_gt hr]

theorem actualOriginalVFrameChangingSlots_xor (frame : Fin 4 → Bool) (r s : Fin 5) (hrs : r ≤ s) :
    switchXor (actualOriginalVChangingSlots frame r) (changingSlots r s) =
      actualOriginalVChangingSlots frame s := by
  change switchXor (frameDifference frame (actualOriginalVFrameOfPivot r)) (changingSlots r s) =
    frameDifference frame (actualOriginalVFrameOfPivot s)
  rw [← namedFrameDifference r s hrs, frameDifference_xor]

/-- Their genuine three-way ambient intersection inverts exactly the
slots that change from the arbitrary frame to either named pivot. -/
def originalVArbitraryTripleSlots (frame : Fin 4 → Bool) (r s : Fin 5) : Finset (Fin 4) :=
  actualOriginalVChangingSlots frame r ∪ actualOriginalVChangingSlots frame s

theorem actualOriginalVFrameNamedSlots_subset_triple (frame : Fin 4 → Bool) (r s : Fin 5) (hrs : r ≤ s) :
    changingSlots r s ⊆ originalVArbitraryTripleSlots frame r s := by
  intro j hj
  have hs : actualOriginalVFrameOfPivot r j ≠ actualOriginalVFrameOfPivot s j := by
    rw [← namedFrameDifference r s hrs] at hj
    exact (Finset.mem_filter.mp hj).2
  apply Finset.mem_union.mpr
  by_cases h : frame j = actualOriginalVFrameOfPivot r j
  · exact Or.inr ((actualOriginalVChangingSlots_mem frame s j).mpr (fun h' => hs (h.symm.trans h')))
  · exact Or.inl ((actualOriginalVChangingSlots_mem frame r j).mpr h)

variable (K : Type u) [Field K] [CharZero K]

def originalVArbitraryCommonDense (frame : Fin 4 → Bool) (r : Fin 5) (J : Finset (Fin 4)) :
    AmbientOverlap K J →+* OldVDense K :=
  (localizedGraphGamma K r J).comp (partialAmbientSwitch K J (actualOriginalVChangingSlots frame r))

theorem originalVArbitraryCommonDense_triangle (frame : Fin 4 → Bool) (r s : Fin 5) (hrs : r ≤ s)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) (hM : changingSlots r s ⊆ J) :
    originalVArbitraryCommonDense K frame r J = originalVArbitraryCommonDense K frame s J := by
  let L := actualOriginalVChangingSlots frame r
  let M := changingSlots r s
  apply RingHom.ext
  intro a
  have hr := DFunLike.congr_fun (graphGamma_partial_transition K r s hrs J hM)
    (partialAmbientSwitch K J L a)
  change localizedGraphGamma K s J (partialAmbientSwitch K J M (partialAmbientSwitch K J L a)) =
    localizedGraphGamma K r J (partialAmbientSwitch K J L a) at hr
  have hx := DFunLike.congr_fun (partialAmbientSwitch_xor_comp K J L M hL) a
  change partialAmbientSwitch K J M (partialAmbientSwitch K J L a) =
    partialAmbientSwitch K J (switchXor L M) a at hx
  change localizedGraphGamma K r J (partialAmbientSwitch K J L a) =
    localizedGraphGamma K s J (partialAmbientSwitch K J (actualOriginalVChangingSlots frame s) a)
  rw [← hr, hx]
  exact congrArg (fun q => localizedGraphGamma K s J (partialAmbientSwitch K J q a))
    (actualOriginalVFrameChangingSlots_xor frame r s hrs)

abbrev OriginalVArbitraryCommonCut (frame : Fin 4 → Bool) (r : Fin 5) (J : Finset (Fin 4)) :=
  AmbientOverlap K J ⧸ RingHom.ker (originalVArbitraryCommonDense K frame r J)

def originalVArbitraryCommonToPivot (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) :
    OriginalVArbitraryCommonCut K frame r J ≃+* CommonGraphOverlap K r J :=
  ActualGraphCut.transportAffineCut (originalVArbitraryCommonDense K frame r J) (localizedGraphGamma K r J)
    (originalPartialAmbientSwitchEquiv K J (actualOriginalVChangingSlots frame r) hL) rfl

def originalVArbitraryCommonToOtherPivot (frame : Fin 4 → Bool) (r s : Fin 5) (hrs : r ≤ s)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J)
    (hM : changingSlots r s ⊆ J) (hS : actualOriginalVChangingSlots frame s ⊆ J) :
    OriginalVArbitraryCommonCut K frame r J ≃+* CommonGraphOverlap K s J :=
  ActualGraphCut.transportAffineCut (originalVArbitraryCommonDense K frame r J) (localizedGraphGamma K s J)
    (originalPartialAmbientSwitchEquiv K J (actualOriginalVChangingSlots frame s) hS)
    (originalVArbitraryCommonDense_triangle K frame r s hrs J hL hM).symm

theorem originalVArbitraryCommon_cut_cocycle (frame : Fin 4 → Bool) (r s : Fin 5) (hrs : r ≤ s)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J)
    (hM : changingSlots r s ⊆ J) (hS : actualOriginalVChangingSlots frame s ⊆ J) :
    (commonGraphTransition K r s hrs J hM).comp (originalVArbitraryCommonToPivot K frame r J hL).toRingHom =
      (originalVArbitraryCommonToOtherPivot K frame r s hrs J hL hM hS).toRingHom := by
  let L := actualOriginalVChangingSlots frame r
  let M := changingSlots r s
  let T := actualOriginalVChangingSlots frame s
  let G := originalVArbitraryCommonDense K frame r J
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change commonGraphTransition K r s hrs J hM
      (originalVArbitraryCommonToPivot K frame r J hL (Ideal.Quotient.mk (RingHom.ker G) a)) =
    originalVArbitraryCommonToOtherPivot K frame r s hrs J hL hM hS
      (Ideal.Quotient.mk (RingHom.ker G) a)
  have hr : originalVArbitraryCommonToPivot K frame r J hL (Ideal.Quotient.mk (RingHom.ker G) a) =
      commonOverlapMk K r J (partialAmbientSwitch K J L a) :=
    ActualGraphCut.transportAffineCut_mk G (localizedGraphGamma K r J)
      (originalPartialAmbientSwitchEquiv K J L hL) rfl a
  have hs : originalVArbitraryCommonToOtherPivot K frame r s hrs J hL hM hS
      (Ideal.Quotient.mk (RingHom.ker G) a) = commonOverlapMk K s J (partialAmbientSwitch K J T a) :=
    ActualGraphCut.transportAffineCut_mk G (localizedGraphGamma K s J)
      (originalPartialAmbientSwitchEquiv K J T hS)
      (originalVArbitraryCommonDense_triangle K frame r s hrs J hL hM).symm a
  rw [hr, hs, commonGraphTransition_mk]
  have hx := DFunLike.congr_fun (partialAmbientSwitch_xor_comp K J L M hL) a
  change partialAmbientSwitch K J M (partialAmbientSwitch K J L a) =
    partialAmbientSwitch K J (switchXor L M) a at hx
  exact congrArg (commonOverlapMk K s J) (hx.trans
    (congrArg (fun q => partialAmbientSwitch K J q a) (actualOriginalVFrameChangingSlots_xor frame r s hrs)))

#print axioms actualOriginalVFrameChangingSlots_xor
#print axioms actualOriginalVFrameNamedSlots_subset_triple
#print axioms originalVArbitraryCommonDense_triangle
#print axioms originalVArbitraryCommon_cut_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
