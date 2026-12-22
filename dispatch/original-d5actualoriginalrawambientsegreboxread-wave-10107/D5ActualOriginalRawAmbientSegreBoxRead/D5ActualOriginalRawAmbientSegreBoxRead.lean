import HROriginalKMRawAmbientFiveFlip

/-! The local affine Segre reads of the original before-Wire
ambient. A standard chart is indexed by the same five marked
bits as its literal old chart, and its coordinates are the ratios
with the other five-bit homogeneous labels. -/
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMOriginalRawAmbientDescriptors HROriginalRawAmbientFiveFlip

abbrev OriginalRawSegreKey := Option (Fin 4) → Bool

abbrev OriginalRawSegreVariable (a : RawOriginalProjectiveFrame) :=
  {b : OriginalRawSegreKey // b ≠ frameMarks a}

def originalRawSegreDifference (a : RawOriginalProjectiveFrame) (b : OriginalRawSegreKey) :
    Finset (Option (Fin 4)) :=
  Finset.univ.filter (fun i => frameMarks a i ≠ b i)

def originalRawSegreFlipKey (a : RawOriginalProjectiveFrame) (j : Option (Fin 4)) :
    OriginalRawSegreKey :=
  fun i => if i = j then Bool.not (frameMarks a i) else frameMarks a i

private theorem originalRawSegreNot_ne_self (b : Bool) : Bool.not b ≠ b := by
  cases b <;> decide

def originalRawSegreSingleFlip (a : RawOriginalProjectiveFrame) (j : Option (Fin 4)) :
    OriginalRawSegreVariable a :=
  ⟨originalRawSegreFlipKey a j, by
    intro h
    have h' : Bool.not (frameMarks a j) = frameMarks a j := by
      simpa [originalRawSegreFlipKey] using congrFun h j
    exact originalRawSegreNot_ne_self (frameMarks a j) h'⟩

theorem originalRawSegreDifference_singleFlip (a : RawOriginalProjectiveFrame)
    (j : Option (Fin 4)) :
    originalRawSegreDifference a (originalRawSegreSingleFlip a j).val = {j} := by
  ext i
  by_cases h : i = j
  · subst i
    have hn : frameMarks a j ≠ Bool.not (frameMarks a j) :=
      (originalRawSegreNot_ne_self (frameMarks a j)).symm
    simp [originalRawSegreDifference, originalRawSegreSingleFlip, originalRawSegreFlipKey, hn]
  · simp [originalRawSegreDifference, originalRawSegreSingleFlip, originalRawSegreFlipKey, h]

universe u
variable (K : Type u) [Field K]

local instance originalRawSegreAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

abbrev OriginalRawSegreBoxRing (a : RawOriginalProjectiveFrame) :=
  MvPolynomial (OriginalRawSegreVariable a) (HROriginalWireBase.Raw K)

def originalRawSegreMonomial (a : RawOriginalProjectiveFrame) (b : OriginalRawSegreKey) :
    FirstOriginalReciprocalRawFour K :=
  ∏ j ∈ originalRawSegreDifference a b, ambientMarkedSlot K j

def originalRawSegreBoxRead (a : RawOriginalProjectiveFrame) :
    OriginalRawSegreBoxRing K a →+* FirstOriginalReciprocalRawFour K :=
  MvPolynomial.eval₂Hom (originalRawAmbientBaseRead K) (fun b => originalRawSegreMonomial K a b.val)

theorem originalRawSegreBoxRead_C (a : RawOriginalProjectiveFrame) (c : HROriginalWireBase.Raw K) :
    originalRawSegreBoxRead K a (MvPolynomial.C c) = originalRawAmbientBaseRead K c :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalRawSegreBoxRead_X (a : RawOriginalProjectiveFrame) (b : OriginalRawSegreVariable a) :
    originalRawSegreBoxRead K a (MvPolynomial.X b) = originalRawSegreMonomial K a b.val :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalRawSegreBoxRead_singleFlip (a : RawOriginalProjectiveFrame)
    (j : Option (Fin 4)) :
    originalRawSegreBoxRead K a (MvPolynomial.X (originalRawSegreSingleFlip a j)) =
      ambientMarkedSlot K j := by
  rw [originalRawSegreBoxRead_X, originalRawSegreMonomial, originalRawSegreDifference_singleFlip,
    Finset.prod_singleton]

#print axioms originalRawSegreDifference_singleFlip
#print axioms originalRawSegreBoxRead_C
#print axioms originalRawSegreBoxRead_X
#print axioms originalRawSegreBoxRead_singleFlip

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
