import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryQuasiInverts31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryLocalization31

/-! Only the exact ordinary perfect-cone localization clause remains as
the named input for the common quotient. Native quasi inversion is
proved internally, using the chosen actual epsilon. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

abbrev NativeAllKoszulPublishedPerfectOnly31 :=
  (nativeAllKoszulOrdinaryAfterFirst31 s Q
    (nativeAllKoszulOrdinaryQuasiInverts31 s Q)).IsLocalization
      (nativeKoszulPerfectConeFamily31 s)

def nativeAllKoszulPublishedVerdier_of_perfect31
    (h : NativeAllKoszulPublishedPerfectOnly31 s Q) : NativeAllKoszulPublishedVerdier31 s Q where
  acyclic := nativeAllKoszulOrdinaryQuasiInverts31 s Q
  perfect := h

#print axioms NativeAllKoszulPublishedPerfectOnly31
#print axioms nativeAllKoszulPublishedVerdier_of_perfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
