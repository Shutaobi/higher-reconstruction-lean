import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalOpenInclusion31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeFactorInjective31

/-! The normalizing whole factor identifies the true dense open
positive-affine chamber faithfully inside the same closure, with no
quotient by rotations or relabellings. No boundary atlas is inferred. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalOpenInclusion_injective31 :
    Function.Injective (cf31ARRTWOriginalOpenInclusion31 (b := b) (n := n)) := by
  intro q r e
  induction q using Quotient.inductionOn with
  | h U =>
    induction r using Quotient.inductionOn with
    | h V =>
      have h : cf31ARRTWOpenEllipsoid31 U (cf31ARRTWWholeRetained31 b n) =
          cf31ARRTWOpenEllipsoid31 V (cf31ARRTWWholeRetained31 b n) := by
        have h' := congrArg
          (fun x : cf31ARRTWOpenEllipsoidClosure31 b n => x.val (cf31ARRTWWholeRetained31 b n)) e
        change cf31ARRTWOpenOrbitEllipsoid31 (Quotient.mk _ U) (cf31ARRTWWholeRetained31 b n) =
          cf31ARRTWOpenOrbitEllipsoid31 (Quotient.mk _ V) (cf31ARRTWWholeRetained31 b n) at h'
        rw [cf31ARRTWOpenOrbitEllipsoid_mk31,cf31ARRTWOpenOrbitEllipsoid_mk31] at h'
        exact h'
      apply (cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)).injective
      exact cf31ARRTWWholeFactor_normalized_injective31 U V h

#print axioms cf31ARRTWOriginalOpenInclusion_injective31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
