import D5ActualOriginalRawAmbientSegreChangeProduct

/-! The original same-first frame change has a separate exact
Segre ratio read. Here the first marked coordinate is not inverted. -/
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOpenRanges
open HROriginalKMOriginalRawAmbientRefinement HROriginalKMOriginalRawAmbientDescriptors
open HROriginalRawAmbientFiveFlip

universe u
variable (K : Type u) [Field K]

local instance rawSegreSameWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawSegreSameOverlap (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))

theorem originalRawSegreSameMonomial_reads (J : Finset (Fin 4)) (a : RawOriginalProjectiveFrame)
    (c : OriginalRawSegreKey) :
    originalRawSegreProductBy (rawSameSlot K J) a c =
      openRead (FirstUProduct K) J (originalRawSegreMonomial K a c) := by
  simp only [originalRawSegreProductBy, originalRawSegreMonomial, map_prod, rawSameSlot]

theorem originalRawSegreSameMonomial_change (a b : RawOriginalProjectiveFrame)
    (J : Finset (Fin 4)) (hFirst : a.firstV = b.firstV)
    (hJ : originalVFrameDiff b.residual a.residual ⊆ J) (c : OriginalRawSegreKey) :
    originalRawSegreProductBy (rawSameSlot K J) a (frameMarks b) *
      partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual)
        (originalRawSegreProductBy (rawSameSlot K J) b c) =
      originalRawSegreProductBy (rawSameSlot K J) a c := by
  let t := partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual)
  have ht :
      partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual)
          (originalRawSegreProductBy (rawSameSlot K J) b c) =
        originalRawSegreProductBy (fun j => t (rawSameSlot K J j)) b c := by
    change t (originalRawSegreProductBy (rawSameSlot K J) b c) = _
    simp only [originalRawSegreProductBy, map_prod]
  rw [ht]
  apply originalRawSegreProductBy_change
  · intro j h
    cases j with
    | none => exact rawSameSlot_first_fixed K J (originalVFrameDiff b.residual a.residual)
    | some j =>
      have hn : j ∉ originalVFrameDiff b.residual a.residual :=
        fun hm => (originalVFrameDiff_mem b.residual a.residual j).mp hm h.symm
      exact rawSameSlot_residual_fixed K J (originalVFrameDiff b.residual a.residual) j hn
  · intro j h
    cases j with
    | none => exact (h hFirst).elim
    | some j =>
      have hm := (originalVFrameDiff_mem b.residual a.residual j).mpr (fun he => h he.symm)
      exact rawSameSlot_residual_inverse K J (originalVFrameDiff b.residual a.residual) j hm (hJ hm)

#print axioms originalRawSegreSameMonomial_reads
#print axioms originalRawSegreSameMonomial_change

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
