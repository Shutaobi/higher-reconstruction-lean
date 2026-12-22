import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerExactRow21
import HigherReconstruction.FAPrime

/-! The same 8077 Coker row on the exact original closed arrow,
specialized at the prime without replacing either map or any object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalCokerPrimeSliceTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalCokerPrimeSliceTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalStandardClosedCokerSlice21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x)) :
    Slice R (s.entryCok T.down).M (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M := by
  have h := literalStandardClosedCoker_shortExactR21 s a hnz
  exact ⟨s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i,
    s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a),h.1,h.2.1,h.2.2⟩

variable (p : Ideal R) [p.IsPrime]
private abbrev literalCokerPrimeModule21 (B : Factor (P k I) F) : Type u :=
  LocalizedModule p.primeCompl (s.entryCok B).M
local notation "Cₚ" => literalCokerPrimeModule21 s p

def literalStandardClosedCokerPrimeSlice21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x)) :
    Slice (Localization p.primeCompl) (Cₚ T.down)
      (Cₚ (literalStandardConeOfClosed21 φ₀ a).down) (Cₚ (Factor.literalSuspendFactor31 Q.down)) :=
  specialize p.primeCompl (literalStandardClosedCokerSlice21 s a hnz)

theorem literalStandardClosedCokerPrimeSlice_arrows21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x)) :
    (literalStandardClosedCokerPrimeSlice21 s p a hnz).i =
      LocalizedModule.map p.primeCompl (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i) ∧
    (literalStandardClosedCokerPrimeSlice21 s p a hnz).p =
      LocalizedModule.map p.primeCompl (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)) :=
  ⟨rfl,rfl⟩

#print axioms literalStandardClosedCokerSlice21
#print axioms literalStandardClosedCokerPrimeSlice21
#print axioms literalStandardClosedCokerPrimeSlice_arrows21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
