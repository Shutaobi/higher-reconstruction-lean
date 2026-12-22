import HigherReconstruction.DiagonalBRTVActualFoldedResidueMaximalScalar31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerCoverMapZero31

/-! The precise actual folded residue representative has its actual
free-cover stable identity annihilated by the maximal ideal. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita
open MvPowerSeries FormalDiagonalHessian DiagonalMixed
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (a : Affine F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 170000
local notation "P₀" => (Z2.fold (point hb))
local notation "X" => s.entryCok (P₀)
local notation "C" => s.actualLiteralEntryCokEvenCover31 (P₀)

include h in
theorem actualFoldedResidue_coverMaximalScalarZero31
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
    (hF : F ≠ 0) {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (C).freePart.mkQ (r • (LinearMap.id : (X).M →ₗ[R] (X).M)) = 0 :=
  actualLiteralCoker_coverZero_of_originalProjection31 k s (Q:=ULift.up (P₀)) a hEq
    (r • (LinearMap.id : (X).M →ₗ[R] (X).M))
    (actualSYReferenceFoldedPV_maximalScalarZero31 k s h hb hF hr)

#print axioms actualFoldedResidue_coverMaximalScalarZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
