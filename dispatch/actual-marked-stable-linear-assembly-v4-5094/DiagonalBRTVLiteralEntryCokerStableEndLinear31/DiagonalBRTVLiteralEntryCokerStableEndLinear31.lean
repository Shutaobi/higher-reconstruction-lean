import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableEndLinearLaws31

/-! Assemble the verified original comparison with its actual
restricted-scalar structure, keeping the same H⁰ classes and quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 170000
private abbrev literalStableLinearEndTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalStableLinearEndTable31 F
local notation "C" => actualLiteralEntryCokEvenCover31 s Q.down

def actualLiteralCokerEndCoverLinearEquiv31
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    letI : Module k (C).stable := Module.compHom (C).stable (algebraMap k R)
    (ℒ).Hom Q Q 0 ≃ₗ[k] (C).stable := by
  letI : Module k (C).stable := Module.compHom (C).stable (algebraMap k R)
  refine
    { toEquiv := s.actualLiteralCokerEndCoverEquiv31 (Q:=Q) hnz
      map_add' := s.actualLiteralCokerEndCoverEquiv_add31 hnz
      map_smul' := ?_ }
  intro r x
  exact s.actualLiteralCokerEndCoverEquiv_algebra_smul31 hnz r x

#print axioms actualLiteralCokerEndCoverLinearEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
