import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFiniteEnd21
import HigherReconstruction.DiagonalBRTVLiteralNativeVariablePowerIdentityBoundary21

/-! The actual recorded right-Hull preimage Z admits the original signed
native degree-minus-one scalar boundaries. The old q_R, Y, Z and carry
are passed through without selecting a new object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (idP)
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R)

theorem actualTransportedRightLiteralCoordinatePowerBoundary21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) (order : LiteralStandardTakahashiPublished21 k s)
    (qR : Route ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)) (T₀).supported)
    (Y : (T₀).supported.Obj)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (hZ : qR.carries Z Y) :
    ∃ N : ℕ, ∀ i : I, ∃ w : (Z2.literalNativeScalarEnd21 Z.val).X (-1),
      (Z2.literalNativeScalarEnd21 Z.val).d (-1) w =
        ((MvPowerSeries.X i : P k I) ^ N) • idP (Z2.castProbe Z.val) :=
  Z2.literalNativeVariablePowerIdentityBoundary21 Z.val
    (actualTransportedRightLiteralFiniteEnd21 s p a hF sq hb order qR Y Z hZ)

#print axioms actualTransportedRightLiteralCoordinatePowerBoundary21

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
