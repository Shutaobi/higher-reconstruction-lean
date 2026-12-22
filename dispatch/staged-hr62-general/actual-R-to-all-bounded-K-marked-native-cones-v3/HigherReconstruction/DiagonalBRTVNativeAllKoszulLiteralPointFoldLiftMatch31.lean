import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointMatch31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalIsoMatch31

/-! Lift the exact actual two-term parity-frame iso before
specializing to the printed point; the target type is inferred
from that checked actual literal iso on both labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory BoundedCoh BoundedQuotient KoszulBounded31 SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
open TableHomLift31 (liftTableMatchOfOriginalIso31)
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
set_option maxRecDepth 4700

def nativeAllKoszulLiteralTwoTermFoldLiftMatch31 (V : Z2.Label F) :=
  liftTableMatchOfOriginalIso31 (Z2.literal (algebraMap k (P k I)) F).dg
    (literalTwoTermCohsFoldHZeroIso31 V)

abbrev nativeAllKoszulPrintedPointLabel31 : Z2.Label F :=
  ULift.up (Z2.fold (point hb))

def nativeAllKoszulLiteralPointFoldLiftMatch31 :=
  nativeAllKoszulLiteralTwoTermFoldLiftMatch31 (nativeAllKoszulPrintedPointLabel31 hb)

#print axioms nativeAllKoszulLiteralTwoTermFoldLiftMatch31
#print axioms nativeAllKoszulPrintedPointLabel31
#print axioms nativeAllKoszulLiteralPointFoldLiftMatch31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
