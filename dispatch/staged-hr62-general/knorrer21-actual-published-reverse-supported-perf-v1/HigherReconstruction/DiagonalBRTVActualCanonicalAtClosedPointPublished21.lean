import HigherReconstruction.DiagonalBRTVActualCanonicalAtClosedPointNativeTest21
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiOrder21

/-! The actual native finite-End cut on the same printed canonical
singularity, specialized to the named standard Coker/Takahashi order. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I} {b : I → P k I}

theorem actualCanonicalAtClosedPointOfStandardPublished21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0)
    (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
    (order : LiteralStandardTakahashiPublished21 k s) :
    Hyperbolic.AtClosedPoint (actualSYReferenceSingularity31 k (R:=R)) :=
  actualCanonicalAtClosedPointOfNativeTest21 s p a hF sq hb
    (actualNativeTestTakahashi_of_standardPublished21 k s order)

#print axioms actualCanonicalAtClosedPointOfStandardPublished21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
