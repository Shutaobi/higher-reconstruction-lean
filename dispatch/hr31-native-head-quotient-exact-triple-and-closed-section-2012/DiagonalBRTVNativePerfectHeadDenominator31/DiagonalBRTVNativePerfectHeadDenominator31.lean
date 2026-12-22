import HigherReconstruction.DiagonalBRTVNativePerfectShiftOne31
import HigherReconstruction.DiagonalBRTVNativeConeTargetInCancellation31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-!
A closed native degree-zero head with perfect source is killed by
postcomposing its own literal target-cone inclusion. This inclusion
is an actual generator of the specified native perfect-cone
localization; the killing homotopy is the same cone's source entry.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}
variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)

def perfectHeadDenominator31 : B ⟶ cone f hf :=
  chainFromCycle (targetIn f hf) (targetIn_closed f hf)

theorem perfectHeadDenominator_inverts31 (hA : nativePerfectK31 R A) :
    (perfectCone31 R) (perfectHeadDenominator31 f hf) := by
  change nativePerfectK31 R (targetInCone31 f hf)
  exact (nativePerfectK31_iff_of_quasi (targetInCone31_project f hf)
    (targetInCone31_project_quasi f hf)).mpr (nativePerfectK_shiftOne31 R hA)

theorem perfectHeadDenominator_kills31 (hA : nativePerfectK31 R A) :
    (perfectCone31 R) (perfectHeadDenominator31 f hf) ∧
      ∃ h : Homogeneous A (cone f hf) (-1), delta (-1) h = compose (targetIn f hf) f :=
  ⟨perfectHeadDenominator_inverts31 f hf hA,⟨sourceIn f hf,sourceIn_delta f hf⟩⟩

#print axioms perfectHeadDenominator_inverts31
#print axioms perfectHeadDenominator_kills31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31
end
