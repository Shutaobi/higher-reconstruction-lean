import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingRoof31
import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingConePerfect31

/-! Second-quotient inversion of the actual two shifted Coker roofs,
separately from the native cone comparison and perfectness. This neither
defines a shift on the second quotient nor claims fullness or iteration. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddShiftedConnectingRoof_qPerfIsIso31 [Fintype I] (a : Affine F) (r : ℤ) :
    IsIso ((qPerf31 R).map (actualLiteralOddShiftedConnectingRoof31 s Q a r)) :=
  actualNativeShiftedRawConnectingRoof_postIso_qPerfIsIso31
    (actualLiteralOddStalkConeProjection31 s Q) (actualLiteralOddConnectingOut31 s Q) r
    (actualLiteralOddStalkConeProjection31_quasi31 s Q a)
    (actualLiteralOddShiftedConnectingOut_perfect31 s Q r)
    ((qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.entryCok Q) r))

theorem actualLiteralEvenShiftedConnectingRoof_qPerfIsIso31 [Fintype I] (a : Affine F) (r : ℤ) :
    IsIso ((qPerf31 R).map (actualLiteralEvenShiftedConnectingRoof31 s Q a r)) :=
  actualNativeShiftedRawConnectingRoof_postIso_qPerfIsIso31
    (actualLiteralEvenStalkConeProjection31 s Q) (actualLiteralEvenConnectingOut31 s Q) r
    (actualLiteralEvenStalkConeProjection31_quasi31 s Q a)
    (actualLiteralEvenShiftedConnectingOut_perfect31 s Q r)
    ((qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.literalShiftCokCoh31 Q) r))

#print axioms actualLiteralOddShiftedConnectingRoof_qPerfIsIso31
#print axioms actualLiteralEvenShiftedConnectingRoof_qPerfIsIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
