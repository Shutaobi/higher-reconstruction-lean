import D5ActualOriginalRawAmbientSegreChangeProduct

/-! Both original mixed-frame legs read the same Segre ratio on
their literal overlap. The right ratios use the actual original
first reciprocal and residual coordinate switches. -/
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOpenRanges
open HROriginalKMOriginalRawAmbientRefinement HROriginalKMOriginalRawAmbientDescriptors
open HROriginalRawAmbientFiveFlip

universe u
variable (K : Type u) [Field K]

local instance rawSegreMixedWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawSegreMixedFirst : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance rawSegreMixedOverlap (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

theorem originalRawSegreMixedMonomial_reads (J : Finset (Fin 4)) (a : RawOriginalProjectiveFrame)
    (c : OriginalRawSegreKey) :
    originalRawSegreProductBy (rawMixedSlot K J) a c =
      actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J (originalRawSegreMonomial K a c)) := by
  simp only [originalRawSegreProductBy, originalRawSegreMonomial, map_prod, rawMixedSlot, rawSameSlot]

theorem originalRawSegreMixedMonomial_change (a b : RawOriginalProjectiveFrame)
    (J : Finset (Fin 4)) (hJ : originalVFrameDiff b.residual a.residual ⊆ J)
    (c : OriginalRawSegreKey) :
    originalRawSegreProductBy (rawMixedSlot K J) a (frameMarks b) *
      actualRawProjectiveFrameTransition K b a J (originalRawSegreProductBy (rawMixedSlot K J) b c) =
      originalRawSegreProductBy (rawMixedSlot K J) a c := by
  let t := actualRawProjectiveFrameTransition K b a J
  have ht :
      actualRawProjectiveFrameTransition K b a J (originalRawSegreProductBy (rawMixedSlot K J) b c) =
        originalRawSegreProductBy (fun j => t (rawMixedSlot K J j)) b c := by
    change t (originalRawSegreProductBy (rawMixedSlot K J) b c) = _
    simp only [originalRawSegreProductBy, map_prod]
  rw [ht]
  apply originalRawSegreProductBy_change
  · intro j h
    cases j with
    | none => exact rawMixedSlot_first_fixed K b a J h.symm
    | some j => exact rawMixedSlot_residual_fixed K b a J j h.symm
  · intro j h
    cases j with
    | none => exact rawMixedSlot_first_inverse K b a J (fun he => h he.symm)
    | some j =>
      have hba : b.residual j ≠ a.residual j := fun he => h he.symm
      exact rawMixedSlot_residual_inverse K b a J j hba
        (hJ ((originalVFrameDiff_mem b.residual a.residual j).mpr hba))

#print axioms originalRawSegreMixedMonomial_reads
#print axioms originalRawSegreMixedMonomial_change

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
