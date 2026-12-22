import HigherReconstruction.DiagonalBRTVFrozenPrintedLiteralEntryEndsOfSupported31
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31

/-! The actual literal End zigzag with the externally named Lowen and
Keller inputs wired through the very same published Standard used in the
original printed recovery. An arbitrary extra Hoch.Uniform is not used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open Axis.Residual PointRecovery.Morita.Table.Walk
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch Characteristic.Upper
open Axis.MatrixBar.FirstJet
universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] (A : Split k I D)
set_option maxHeartbeats 850000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)


universe w
variable {I' : Type u} [Fintype I'] [DecidableEq I'] {D' : Type w} [Fintype D']
variable (B : Split k I' D')


variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
  {S : Singularity k R₀} {T : Singularity k R₁}


variable (Js : ∀ C : PointRecovery.Morita.Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : PointRecovery.Morita.Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
  (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
  (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)

include Js Jl Ks Kl Ka Kd in
theorem frozenPrintedLiteralEntryEndsOfSupportedPublished31
    {nz : A.potential ≠ 0} {nz' : B.potential ≠ 0}
    (U : Singularity.ComparisonAtPrintedPoint31 A e S nz)
    (V : Singularity.ComparisonAtPrintedPoint31 B e' T nz')
    (p : OnPerfect S.supported T.supported) :
    Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B) :=
  frozenPrintedLiteralEntryEndsOfSupported31 A B
    (actualWalkStandardFromPublished31.{u,u} Js Jl Ks Kl Ka Kd).uniform U V p

#print axioms frozenPrintedLiteralEntryEndsOfSupportedPublished31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
