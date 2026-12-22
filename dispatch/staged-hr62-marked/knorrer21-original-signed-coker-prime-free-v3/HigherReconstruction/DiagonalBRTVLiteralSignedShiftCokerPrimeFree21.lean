import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21
import HigherReconstruction.FAPrime
import HigherReconstruction.FCBase
import HigherReconstruction.NBResolve
import HigherReconstruction.HHPeriodLocalize

/-! Localize the already checked signed shift row of the original
factor Q. If its actual suspended Coker is free at p, the unchanged
signed inclusion is split into the original free middle, so the
original Coker is free at p. No comparison with an arbitrary MCM row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (p : Ideal R) [p.IsPrime] (Q : Factor (P k I) F)
private abbrev literalSignedShiftPrimeCoker21 (B : Factor (P k I) F) : Type u :=
  LocalizedModule p.primeCompl (s.entryCok B).M
local notation "Rₚ" => Localization p.primeCompl
local notation "Cₚ" => literalSignedShiftPrimeCoker21 s p
local notation "S₁" => Factor.literalSuspendFactor31 Q
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSignedShiftCokerPrimeSlice21 (aAff : Affine F) :
    Slice (Rₚ) (Cₚ Q) (LocalizedModule p.primeCompl (s.literalShiftFreeCoh31 Q).M) (Cₚ (S₁)) := by
  have h := literalSignedShift_shortExactFreeR21 s Q aAff
  let e : Slice R (s.entryCok Q).M (s.literalShiftFreeCoh31 Q).M (s.entryCok (S₁)).M :=
    ⟨literalShiftInclR31 s Q,literalSignedShiftQuotientR21 s Q,h.2.1,h.2.2.1,h.2.2.2⟩
  exact specialize p.primeCompl e

theorem literalSignedShiftCokerPrimeSlice_arrows21 (aAff : Affine F) :
    (literalSignedShiftCokerPrimeSlice21 (s:=s) (p:=p) (Q:=Q) aAff).i =
      LocalizedModule.map p.primeCompl (literalShiftInclR31 s Q) ∧
    (literalSignedShiftCokerPrimeSlice21 (s:=s) (p:=p) (Q:=Q) aAff).p =
      LocalizedModule.map p.primeCompl (literalSignedShiftQuotientR21 s Q) :=
  ⟨rfl,rfl⟩

theorem literalSignedShiftCoker_freeAtPrime_of_freeSusp21 (aAff : Affine F)
    (hSusp : Module.Free (Rₚ) (Cₚ (S₁))) : Module.Free (Rₚ) (Cₚ Q) := by
  letI := hSusp
  letI : Module.Free R (s.literalShiftFreeCoh31 Q).M := (literalSignedShift_shortExactFreeR21 s Q aAff).1
  letI : Module.Free (Rₚ) (LocalizedModule p.primeCompl (s.literalShiftFreeCoh31 Q).M) := free_loc p.primeCompl
  letI : Module.Finite R (s.entryCok Q).M := (s.entryCok Q).finite
  letI : Module.Finite (Rₚ) (Cₚ Q) :=
    FiniteQuotient.Recognition.localized_finite p.primeCompl (s.entryCok Q).M
  letI : IsLocalRing (Rₚ) := _root_.HigherReconstruction.Periodic.Support.local_at p
  let e := literalSignedShiftCokerPrimeSlice21 (s:=s) (p:=p) (Q:=Q) aAff
  obtain ⟨r,hr⟩ := e.retract_proj
  letI : Module.Projective (Rₚ) (Cₚ Q) := Module.Projective.of_split e.i r (LinearMap.ext hr)
  exact _root_.HigherReconstruction.Periodic.Support.local_free

#print axioms literalSignedShiftCokerPrimeSlice21
#print axioms literalSignedShiftCokerPrimeSlice_arrows21
#print axioms literalSignedShiftCoker_freeAtPrime_of_freeSusp21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
