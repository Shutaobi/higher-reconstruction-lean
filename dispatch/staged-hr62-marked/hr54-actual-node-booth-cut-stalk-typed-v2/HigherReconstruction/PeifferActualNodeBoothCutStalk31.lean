import HigherReconstruction.PeifferActualNodeBoothRightECut31
import HigherReconstruction.PeifferBoothNativeProjectiveStalk31

/-! The actual cut of eΛ as a perfect stalk on the same finite subtype. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk BoundedCoh FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

def actualNodeBoothRightECutCoh31 : Coh (ground k).R :=
  StalkBounded.boothCohOfSubmodule31
    ((C (ground k).R (ground k).G).cutE (ActualNodeBoothRightE31 k))
    (actualNodeBoothRightECut_finite31 k)

def actualNodeBoothRightECutStalk31 : BoundedCoh (ground k).R :=
  StalkBounded.object (actualNodeBoothRightECutCoh31 k)

theorem actualNodeBoothRightECutStalk_projective31 :
    NativeBoundedProjective31 (actualNodeBoothRightECutStalk31 k) :=
  StalkBounded.boothNativeProjectiveStalk31 (actualNodeBoothRightECutCoh31 k)
    (actualNodeBoothRightECut_projective31 k)

theorem actualNodeBoothRightECutStalk_perfect31 :
    nativePerfectK31 (ground k).R (actualNodeBoothRightECutStalk31 k) :=
  nativePerfectK31_of_projective (actualNodeBoothRightECutStalk_projective31 k)

#print axioms actualNodeBoothRightECutStalk_projective31
#print axioms actualNodeBoothRightECutStalk_perfect31
end HigherReconstruction.ResidueDual.Node
