import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21
import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerInclusionR31
import HigherReconstruction.DiagonalBRTVLiteralConeRPushout31

/-! For the exact closed first arrow used in the original standard
cone closure, the Coker of that very block cone is the pushout of
the actual closed Coker map along the original signed-shift inclusion.
The other degree-zero arrow is the same original standard Test i.
This is the R-linear pushout datum for the Frobenius comparison,
not an assumption of a stable triangle or thick closure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedRTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedRTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalStandardClosedCokerBottomR21 (a : (ℒ).ZMap Q T 0) :
    (s.literalShiftFreeCoh31 Q.down).M →ₗ[R]
      (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M :=
  literalConeCokerBottomR31 s Q.down T.down
    (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a)

theorem literalStandardClosedCoker_legsR21 (a : (ℒ).ZMap Q T 0) :
    s.onLiteralClosedCoker31 a = literalConeCokerSourceR31 s Q.down T.down
      (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a) ∧
    s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i =
      literalConeCokerInclR31 s Q.down T.down
        (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a) := by
  rcases Q with ⟨q⟩
  rcases T with ⟨t⟩
  let mem := literalClosedMatrix_mem21 φ₀ a
  let comm := literalClosedMatrix_comm21 φ₀ a
  have h : s.onLiteralClosedCoker31 a =
      s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).f :=
    congrArg (fun z : (ℒ).ZMap (ULift.up q) (ULift.up t) 0 => s.onLiteralClosedCoker31 z)
      (literalStandardTestOfClosed_first21 φ₀ a).symm
  have hraw : s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).f =
      literalConeCokerSourceR31 s q t mem comm :=
    literalConeInput_onCokerR31 s q t mem comm
  exact ⟨h.trans hraw,literalConeIncl_onCokerR31 s q t mem comm⟩

theorem literalStandardClosedCoker_pushSquareR21 (a : (ℒ).ZMap Q T 0)
    (z : (s.entryCok Q.down).M) :
    literalStandardClosedCokerBottomR21 s a (literalShiftInclR31 s Q.down z) =
      s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
        (s.onLiteralClosedCoker31 a z) := by
  have h := literalStandardClosedCoker_legsR21 s a
  rw [h.1,h.2]
  exact literalConeCokerPushSquareR31 s Q.down T.down
    (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a) z

variable {M : Type u} [AddCommGroup M] [Module R M]

theorem literalStandardClosedCoker_isPushoutR21 (a : (ℒ).ZMap Q T 0)
    (u : (s.entryCok T.down).M →ₗ[R] M)
    (v : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] M)
    (sq : ∀ z, u (s.onLiteralClosedCoker31 a z)=v (literalShiftInclR31 s Q.down z)) :
    ∃! w : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] M,
      (∀ z, w (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i z)=u z) ∧
      (∀ z, w (literalStandardClosedCokerBottomR21 s a z)=v z) := by
  have h := literalStandardClosedCoker_legsR21 s a
  rw [h.2]
  refine literalConeCoker_isPushoutR31 s Q.down T.down
    (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a) u v ?_
  intro z
  rw [← h.1]
  exact sq z

#print axioms literalStandardClosedCokerBottomR21
#print axioms literalStandardClosedCoker_legsR21
#print axioms literalStandardClosedCoker_pushSquareR21
#print axioms literalStandardClosedCoker_isPushoutR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
