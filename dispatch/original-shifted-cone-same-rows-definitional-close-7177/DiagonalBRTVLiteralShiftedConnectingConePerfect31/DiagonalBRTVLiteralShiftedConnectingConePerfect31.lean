import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingCone31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVLiteralOddConnectingQPerfInversion31
import HigherReconstruction.DiagonalBRTVLiteralEvenConnectingQPerfInversion31

/-! Perfectness of the two raw shifted cones. Only the first quotient is
used to transport the perfect witnesses; this file does not define a
second-derived shift or infer invertibility of any shifted roof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddShiftedConnectingOut_perfect31 (r : ℤ) :
    (perfectCone31 R) (actualLiteralOddShiftedConnectingOut31 s Q r) := by
  change nativePerfectK31 R (chainCone31 (actualLiteralOddShiftedConnectingOut31 s Q r))
  have h : nativePerfectK31 R (chainCone31 (actualLiteralOddConnectingOut31 s Q)) :=
    actualLiteralOddConnectingOut_perfect31 s Q
  exact (nativePerfectK31_iff_of_derivedIso
    ((qAc R).mapIso (actualLiteralOddShiftedConnectingConeIso31 s Q r))).mpr
      (nativePerfectK_shift31 r h)

theorem actualLiteralEvenShiftedConnectingOut_perfect31 (r : ℤ) :
    (perfectCone31 R) (actualLiteralEvenShiftedConnectingOut31 s Q r) := by
  change nativePerfectK31 R (chainCone31 (actualLiteralEvenShiftedConnectingOut31 s Q r))
  have h : nativePerfectK31 R (chainCone31 (actualLiteralEvenConnectingOut31 s Q)) :=
    actualLiteralEvenConnectingOut_perfect31 s Q
  exact (nativePerfectK31_iff_of_derivedIso
    ((qAc R).mapIso (actualLiteralEvenShiftedConnectingConeIso31 s Q r))).mpr
      (nativePerfectK_shift31 r h)

#print axioms actualLiteralOddShiftedConnectingOut_perfect31
#print axioms actualLiteralEvenShiftedConnectingOut_perfect31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
