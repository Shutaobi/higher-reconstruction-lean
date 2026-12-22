import HigherReconstruction.PeifferActualNodeBoothRightECut31
import HigherReconstruction.PeifferBoothNativeProjectiveStalk31

/-! The actual cut of eΛ as a perfect stalk on the same finite subtype. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk BoundedCoh FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

def actualNodeBoothRightECutCoh31 : Coh (ground k).R := by
  letI : AddCommGroup (ActualNodeBoothRightE31 k) :=
    Submodule.addCommGroup (actualNodeBoothRightESub31 k)
  letI : Module (ground k).R (ActualNodeBoothRightE31 k) :=
    actualNodeBoothRightE_baseModule31 k
  let A : Submodule (ground k).R (ActualNodeBoothRightE31 k) :=
    (C (ground k).R (ground k).G).cutE (ActualNodeBoothRightE31 k)
  exact StalkBounded.boothCohOfSubmodule31 (X:=ActualNodeBoothRightE31 k) A
    (actualNodeBoothRightECut_finite31 k)

def actualNodeBoothRightECutStalk31 : BoundedCoh (ground k).R :=
  StalkBounded.object (actualNodeBoothRightECutCoh31 k)

theorem actualNodeBoothRightECutStalk_projective31 :
    NativeBoundedProjective31 (actualNodeBoothRightECutStalk31 k) := by
  let A := actualNodeBoothRightECutCoh31 k
  letI : Module.Projective (ground k).R A.M := actualNodeBoothRightECut_projective31 k
  exact StalkBounded.boothNativeProjectiveStalk31 A
    (inferInstanceAs (Module.Projective (ground k).R A.M))

theorem actualNodeBoothRightECutStalk_perfect31 :
    nativePerfectK31 (ground k).R (actualNodeBoothRightECutStalk31 k) :=
  nativePerfectK31_of_projective (actualNodeBoothRightECutStalk_projective31 k)

#print axioms actualNodeBoothRightECutStalk_projective31
#print axioms actualNodeBoothRightECutStalk_perfect31
end HigherReconstruction.ResidueDual.Node
