import D5ActualKMPrintedOldURawFrameClosure
import D5ActualKMPrintedOldVRawFrameClosure

/-! The two printed first-frame formulas give the actual graph
ideals on all 2×16 entire original ambient charts. Each quotient
comparison reads the original ambient quotient map, without a
further localization on either U or V. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance printedOldAllFrameAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalKMPrintedOldRawFrameIdeal (s : Bool) (f : Fin 4 → Bool) :
    Ideal (FirstOriginalReciprocalRawFour K) :=
  match s with
  | false => RingHom.ker (originalKMPrintedURawFrameRead K f)
  | true => RingHom.ker (originalKMPrintedVRawFrameRead K f)

theorem originalKMPrintedOldRawFrameIdeal_eq (s : Bool) (f : Fin 4 → Bool) :
    originalKMPrintedOldRawFrameIdeal K s f =
      RingHom.ker (wholeRawSameSideBaseDense K s f) := by
  cases s
  · exact originalKMPrintedURawFrame_kernel K f
  · exact originalKMPrintedVRawFrame_kernel K f

abbrev OriginalKMPrintedOldRawFrameClosure (s : Bool) (f : Fin 4 → Bool) :=
  FirstOriginalReciprocalRawFour K ⧸ originalKMPrintedOldRawFrameIdeal K s f

local instance printedOldAllFrameClosureRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

def originalKMPrintedOldRawFrameClosureEquiv (s : Bool) (f : Fin 4 → Bool) :
    OriginalKMPrintedOldRawFrameClosure K s f ≃+* OriginalRawFrameClosureRing K s f :=
  Ideal.quotEquivOfEq (originalKMPrintedOldRawFrameIdeal_eq K s f)

theorem originalKMPrintedOldRawFrameClosureEquiv_ambient (s : Bool) (f : Fin 4 → Bool)
    (x : FirstOriginalReciprocalRawFour K) :
    originalKMPrintedOldRawFrameClosureEquiv K s f
      (Ideal.Quotient.mk (originalKMPrintedOldRawFrameIdeal K s f) x) =
    ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) x := by
  rw [originalKMPrintedOldRawFrameClosureEquiv, Ideal.quotEquivOfEq_mk]
  rfl

#print axioms originalKMPrintedOldRawFrameIdeal_eq
#print axioms originalKMPrintedOldRawFrameClosureEquiv
#print axioms originalKMPrintedOldRawFrameClosureEquiv_ambient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
