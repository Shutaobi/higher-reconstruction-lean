import HigherReconstruction.DiagonalBRTVLiteralEntryCokDepth31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerRep31
import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21
import HigherReconstruction.DiagonalBRTVLiteralShiftMiddleProjective21

/-! Local object applicability for the original Coker model of a
particular closed arrow. Depth is checked on each actual Coker, even
the third object; no stable triangle, projection, or full closure is an
input. The unchanged middle is finite free, not asserted R-injective. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita FiniteQuotient.Recognition.Periodic
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F)
private abbrev literalStandardClosedFrobeniusTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedFrobeniusTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalOriginalCokerRepDepthBound21 (d : ℕ) (U : Z2.Label F) : Prop :=
  Subsingleton ((s.actualLiteralEntryCokerRep31).T U) ∨
    Depth.AtLeast R ((s.actualLiteralEntryCokerRep31).T U) d

theorem literalOriginalCokerRepDepthBound_of_affine21 [Fintype I] [IsLocalRing R]
    (aAff : Affine F) (d : ℕ) (hBase : Depth.AtLeast R R d) (U : Z2.Label F) :
    literalOriginalCokerRepDepthBound21 s d U :=
  s.literalEntryCokDepth31 aAff U.down d hBase

theorem literalStandardClosedFrobeniusLocalObjects21 [Fintype I] [IsLocalRing R]
    {Q T : Z2.Label F} (a : (ℒ).ZMap Q T 0)
    (aAff : Affine F) (d : ℕ) (hBase : Depth.AtLeast R R d) :
    literalOriginalCokerRepDepthBound21 s d Q ∧
    literalOriginalCokerRepDepthBound21 s d T ∧
    literalOriginalCokerRepDepthBound21 s d (literalStandardConeOfClosed21 φ₀ a) ∧
    literalOriginalCokerRepDepthBound21 s d (ULift.up (Factor.literalSuspendFactor31 Q.down)) ∧
    Module.Finite R (s.literalShiftFreeCoh31 Q.down).M ∧
    Module.Free R (s.literalShiftFreeCoh31 Q.down).M :=
  ⟨literalOriginalCokerRepDepthBound_of_affine21 s aAff d hBase Q,
    literalOriginalCokerRepDepthBound_of_affine21 s aAff d hBase T,
    literalOriginalCokerRepDepthBound_of_affine21 s aAff d hBase (literalStandardConeOfClosed21 φ₀ a),
    literalOriginalCokerRepDepthBound_of_affine21 s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down)),
    (s.literalShiftFreeCoh31 Q.down).finite,
    literalShiftFreeCoh_freeFromOddRetract21 s Q.down⟩

#print axioms literalOriginalCokerRepDepthBound21
#print axioms literalOriginalCokerRepDepthBound_of_affine21
#print axioms literalStandardClosedFrobeniusLocalObjects21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
