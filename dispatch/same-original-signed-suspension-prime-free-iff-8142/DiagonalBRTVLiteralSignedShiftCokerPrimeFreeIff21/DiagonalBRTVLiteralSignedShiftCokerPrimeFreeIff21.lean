import HigherReconstruction.DiagonalBRTVLiteralSignedShiftCokerPrimeFree21
import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerR21

/-! The same prime, same exact projective-middle row and same
R-linear double-suspension Coker equivalence. In the reverse
direction use the row again for ΣQ; no relative-injectivity
assertion for arbitrary MCM modules is needed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (p : Ideal R) [p.IsPrime] (Q : Factor (P k I) F)
private abbrev literalSignedShiftPrimeCokerIff21 (B : Factor (P k I) F) : Type u :=
  LocalizedModule p.primeCompl (s.entryCok B).M
local notation "Rₚ" => Localization p.primeCompl
local notation "Cₚ" => literalSignedShiftPrimeCokerIff21 s p
local notation "S₁" => Factor.literalSuspendFactor31 Q
local notation "S₂" => Factor.literalSuspendFactor31 (Factor.literalSuspendFactor31 Q)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShiftCoker_freeAtPrime_iff21 (aAff : Affine F) :
    Module.Free (Rₚ) (Cₚ (S₁)) ↔ Module.Free (Rₚ) (Cₚ Q) := by
  constructor
  · exact literalSignedShiftCoker_freeAtPrime_of_freeSusp21 s p Q aAff
  · intro h
    letI := h
    let E : Cₚ (S₂) ≃ₗ[Rₚ] Cₚ Q :=
      IsLocalizedModule.mapEquiv p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl (s.entryCok (S₂)).M)
        (LocalizedModule.mkLinearMap p.primeCompl (s.entryCok Q).M)
        (Rₚ) (literalDoubleSuspendCokerR21 s Q)
    have h₂ : Module.Free (Rₚ) (Cₚ (S₂)) := Module.Free.of_equiv E.symm
    exact literalSignedShiftCoker_freeAtPrime_of_freeSusp21 s p (S₁) aAff h₂

#print axioms literalSignedShiftCoker_freeAtPrime_iff21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
