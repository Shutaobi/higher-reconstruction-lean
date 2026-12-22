import HigherReconstruction.DiagonalBRTVFoldedPVEntryMaximalScalar31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCancelOnActual31
import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPV31

/-! Specialize true original-projection cancellation to the exact
3093 folded PV arrow, with the actual R/m zero composite. The same
underlying module, lift and normalization appear on both sides. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita
open MvPowerSeries FormalDiagonalHessian DiagonalMixed
universe u
variable (k : Type u) [Field k] {I R : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : Splits F b)
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
local notation "X" => s.entryCok (Z2.fold (point hb))
local notation "V" => actualSYReferenceSingularity31 k (R:=R)

include h in
theorem actualSYReferenceFoldedPV_maximalScalarZero31 (hF : F ≠ 0)
    {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (V).coh.fromMap (M:=X) (N:=X) (r • (LinearMap.id : (X).M →ₗ[R] (X).M)) = 0 :=
  originalProjection_fromMap_zero_of_comp_zero31 (V)
    (r • (LinearMap.id : (X).M →ₗ[R] (X).M)) (s.foldedPVEntryArrow31 h hb)
    (actualSYReferenceFoldedPV_invertible31 k s h hb hF)
    (foldedPVEntry_comp_maximalScalar31 k s h hb hr)

#print axioms actualSYReferenceFoldedPV_maximalScalarZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
