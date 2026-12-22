import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerHZero31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31

/-! The old physical odd-fibre factor of a closed boundary is
the actual original signed-suspension inclusion j_Q. Both
maps are the same d₀ modulo the same power series F. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalBoundarySignedInclTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalBoundarySignedInclTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalShiftInclR_agreesOddFibre21 (Q : Z2.Label F) :
    literalShiftInclR31 s Q.down =
      (show (s.entryCok Q.down).M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M
        from s.literalCokerToOddFibre31 Q) := rfl

def literalBoundarySignedFreeLeg21 (h : ((ℒ).hom Q T).X (-1)) :
    (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M :=
  s.literalOddFibreToCoker31 h

theorem literalBoundary_factorsThroughSignedIncl21 (h : ((ℒ).hom Q T).X (-1)) :
    s.onLiteralClosedCoker31 (literalBoundaryCycle31 φ₀ h) =
      (literalBoundarySignedFreeLeg21 s h).comp (literalShiftInclR31 s Q.down) := by
  rw [literalShiftInclR_agreesOddFibre21 s Q]
  exact s.onLiteralBoundary_factors31 h

#print axioms literalShiftInclR_agreesOddFibre21
#print axioms literalBoundarySignedFreeLeg21
#print axioms literalBoundary_factorsThroughSignedIncl21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
