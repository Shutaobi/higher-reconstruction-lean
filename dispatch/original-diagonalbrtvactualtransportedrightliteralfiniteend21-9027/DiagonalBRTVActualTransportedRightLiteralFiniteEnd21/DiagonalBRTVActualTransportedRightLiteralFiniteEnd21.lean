import HigherReconstruction.DiagonalBRTVActualCanonicalAtClosedPointPublished21

/-! Read finite End⁰ on the already transported literal right label.
The object and carrying witness of the chosen twist route are retained;
no residue substitution or new choice of equivalence is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R)

theorem actualTransportedRightLiteralFiniteEnd21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) (order : LiteralStandardTakahashiPublished21 k s)
    (qR : Route ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)) (T₀).supported)
    (Y : (T₀).supported.Obj)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (hZ : qR.carries Z Y) :
    FiniteDimensional k ((Z2.literal (algebraMap k (P k I)) F).dg.Hom Z.val Z.val 0) := by
  letI : IsNoetherianRing R := s.noetherian
  have hSupport := actualCanonicalAtClosedPointOfStandardPublished21 s p a hF sq hb order
  have hY : FiniteDimensional k ((T₀).supported.dg.Hom Y Y 0) :=
    (hSupport Y.val).mp Y.property
  change FiniteDimensional k
    (((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).dg.Hom Z Z 0)
  exact (qR.fin hZ 0).mpr hY

#print axioms actualTransportedRightLiteralFiniteEnd21

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
