import HigherReconstruction.PeifferActualNodeBoothCutStalk31
import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTableEpsilon31
import HigherReconstruction.DiagonalBRTVCWActualCW73FirstDerived31

/-! The same actual cut eΛe has a unit primitive in the untruncated
singular Yoneda table. This supplies the target contraction on this
named label only. It does not construct the relative source quotient or
identify this choice with the image of another chosen source ε. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk.OmegaCup31 SYStalk.CWArityRows31
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

def actualNodeBoothRightECutEpsilon31 :
    ((actualSYTable31 k (R:=(ground k).R)).hom
      (actualNodeBoothRightECutStalk31 k) (actualNodeBoothRightECutStalk31 k)).X (-1) :=
  actualSYNativePerfectEpsilon31 k
    (actualCW73FirstDerivedHomInvariant31 k (R:=(ground k).R))
    (actualNodeBoothRightECutStalk31 k) (actualNodeBoothRightECutStalk_perfect31 k)

theorem actualNodeBoothRightECutEpsilon_d31 :
    ((actualSYTable31 k (R:=(ground k).R)).hom
      (actualNodeBoothRightECutStalk31 k) (actualNodeBoothRightECutStalk31 k)).d (-1)
        (actualNodeBoothRightECutEpsilon31 k) =
      (actualSYTable31 k (R:=(ground k).R)).id (actualNodeBoothRightECutStalk31 k) :=
  actualSYNativePerfectEpsilon_d31 k
    (actualCW73FirstDerivedHomInvariant31 k (R:=(ground k).R))
    (actualNodeBoothRightECutStalk31 k) (actualNodeBoothRightECutStalk_perfect31 k)

#print axioms actualNodeBoothRightECutEpsilon_d31
end HigherReconstruction.ResidueDual.Node
