import HigherReconstruction.DiagonalBRTVActualLiteralEntryCokerRep31
import HigherReconstruction.DiagonalBRTVActualFoldedPointHZeroUnit31
import HigherReconstruction.DiagonalBRTVActualFoldedResidueStableCoverScalar31
import HigherReconstruction.DiagonalBRTVStableCoverResidueAction31
import HigherReconstruction.DiagonalBRTVLiteralCokerStableCoverIdentity31

/-! On the genuinely reconstructed literal Coker representatives,
the same folded original residue label is a Rep.Residue. Both
the unit and nonvanishing use the actual cover and actual frozen
closed point. The equivalence assumption is on the original Σ.
No periodic category, order classification, or geometry is inferred. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory MvPowerSeries FormalDiagonalHessian DiagonalMixed
open PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (a : Affine F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 155000
local notation "P₀" => (Z2.fold (point hb))
local notation "Q₀" => (ULift.up (P₀) : Z2.Label F)
local notation "C" => s.actualLiteralEntryCokEvenCover31 (P₀)

include h in
theorem actualFoldedCokerRepResidue_scalarIdentity31
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence) (hF : F ≠ 0)
    (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    r • (C).identity = 0 := by
  rw [HigherReconstruction.Periodic.Support.Cover.identity,← map_smul]
  exact actualFoldedResidue_coverMaximalScalarZero31 k s a h hb hEq hF hr

include a h in
theorem actualFoldedCokerRepResidue_identity_ne_zero31 :
    (C).identity ≠ 0 :=
  actualLiteralCoker_coverIdentity_ne_zero31 k s (Q₀) a
    (actualFoldedPointHZeroIdentity_ne_zero31 h hb)

include h in
def actualFoldedCokerRepResidue31
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence) (hF : F ≠ 0) :
    (s.actualLiteralEntryCokerRep31).Residue (Q₀) := by
  let hkill (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :=
    actualFoldedCokerRepResidue_scalarIdentity31 k s a h hb hEq hF r hr
  exact ⟨stableCoverResidueAction31 (C) hkill,
    stableCoverResidueAction_unit31 (C) hkill,
    actualFoldedCokerRepResidue_identity_ne_zero31 k s a h hb⟩

#print axioms actualFoldedCokerRepResidue_scalarIdentity31
#print axioms actualFoldedCokerRepResidue_identity_ne_zero31
#print axioms actualFoldedCokerRepResidue31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
