import HigherReconstruction.DiagonalBRTVLiteralCokerStableRetractPrimeFree21
import HigherReconstruction.DiagonalBRTVLiteralSuspendCokerR31

/-! The actual graded retraction constructor of the original
standard cone closure preserves local freeness from its exact
parity target. Odd degree uses the same positively read literal
suspension Coker, not an arbitrary geometric shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  {F : P k I} (s : Fibre k R F) (p : Ideal R) [p.IsPrime]
private abbrev literalCokerPrimeGrSplitTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
private abbrev literalCokerPrimeGrSplitModule21 (Q : Factor (P k I) F) : Type u :=
  LocalizedModule p.primeCompl (s.entryCok Q).M
local notation "ℒ" => literalCokerPrimeGrSplitTable21 F
local notation "Rₚ" => Localization p.primeCompl
local notation "Cₚ" => literalCokerPrimeGrSplitModule21 s p
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalCokerGrSplit_freeAtPrime_fromParity21 {Q T : Z2.Label F} {n : ℤ}
    (hnz : Function.Injective (fun x : P k I => F*x)) (e : (ℒ).GrSplit Q T n)
    (hT : if n%2=0 then Module.Free (Rₚ) (Cₚ T.down)
      else Module.Free (Rₚ) (Cₚ (Factor.literalSuspendFactor31 T.down))) :
    Module.Free (Rₚ) (Cₚ Q.down) := by
  have h := s.literalGrSplit_actualParityShiftCokerRetract21 hnz e
  refine literalOriginalCokerStableRetract_freeAtPrime21 p h ?_
  by_cases he : n%2=0
  · rw [if_pos he] at hT ⊢
    exact hT
  · rw [if_neg he] at hT ⊢
    letI := hT
    let E : Cₚ (Factor.literalSuspendFactor31 T.down) ≃ₗ[Rₚ]
        LocalizedModule p.primeCompl (s.literalShiftCokCoh31 T.down).M :=
      IsLocalizedModule.mapEquiv p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl (s.entryCok (Factor.literalSuspendFactor31 T.down)).M)
        (LocalizedModule.mkLinearMap p.primeCompl (s.literalShiftCokCoh31 T.down).M)
        (Rₚ) (s.literalSuspendCokerR31 T.down)
    exact Module.Free.of_equiv E

#print axioms literalCokerGrSplit_freeAtPrime_fromParity21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
