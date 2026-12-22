import HigherReconstruction.DiagonalBRTVLiteralShiftCoker31
import HigherReconstruction.DiagonalBRTVEntryCok

/-! Descend the exact original odd free reduction and coker to the same
chosen hypersurface R, with the same Fibre.descend as entryCok. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalShiftFreeCoh31 : Coh R where
  M := Factor.literalShiftFree31 Q
  mod := s.descend (Factor.literalShiftFree_killed31 Q)
  finite := by
    letI := Q.finite (-1)
    letI : Module.Finite (P k I) (Factor.literalShiftFree31 Q) :=
      Module.Finite.of_surjective (LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ
        (Submodule.mkQ_surjective _)
    exact s.finite_descend (Factor.literalShiftFree_killed31 Q)

def literalShiftCokCoh31 : Coh R where
  M := Factor.literalShiftCok31 Q
  mod := s.descend (Factor.literalShiftCok_killed31 Q)
  finite := by
    letI := Q.finite (-1)
    letI : Module.Finite (P k I) (Factor.literalShiftCok31 Q) :=
      Module.Finite.of_surjective (LinearMap.range Q.d₀).mkQ (Submodule.mkQ_surjective _)
    exact s.finite_descend (Factor.literalShiftCok_killed31 Q)

def literalShiftInclR31 : (s.entryCok Q).M →ₗ[R] (s.literalShiftFreeCoh31 Q).M :=
  s.descendMap Q.killed (Factor.literalShiftFree_killed31 Q) (Factor.literalShiftIncl31 Q)

def literalShiftProjR31 : (s.literalShiftFreeCoh31 Q).M →ₗ[R] (s.literalShiftCokCoh31 Q).M :=
  s.descendMap (Factor.literalShiftFree_killed31 Q) (Factor.literalShiftCok_killed31 Q)
    (Factor.literalShiftProj31 Q)

theorem literalShiftInclR_read31 (x : (s.entryCok Q).M) :
    literalShiftInclR31 s Q x = Factor.literalShiftIncl31 Q x := rfl

theorem literalShiftProjR_read31 (x : (s.literalShiftFreeCoh31 Q).M) :
    literalShiftProjR31 s Q x = Factor.literalShiftProj31 Q x := rfl

#print axioms literalShiftFreeCoh31
#print axioms literalShiftCokCoh31
#print axioms literalShiftInclR_read31
#print axioms literalShiftProjR_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
