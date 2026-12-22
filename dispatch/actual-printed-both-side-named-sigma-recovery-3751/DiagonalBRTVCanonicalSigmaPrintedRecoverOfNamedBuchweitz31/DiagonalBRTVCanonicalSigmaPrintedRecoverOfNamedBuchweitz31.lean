import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedEquivOfNamedBuchweitz31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralRecoverPublished31

/-! Both ordinary comparison proofs inside the original printed
recovery are fixed to the genuine 3738 construction. The cross-chart
dg Morita hypothesis remains on these very supported models; this
construction does not infer it from the two ordinary equivalences. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open Axis.Residual PointRecovery.Morita.Table.Walk
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch Characteristic.Upper
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v w
variable {k I I' : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable (A : Split k I D) (B : Split k I' D')
variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  (e : R₀ ≃ₐ[k] Hyp A.potential) (e' : R₁ ≃ₐ[k] Hyp B.potential)
  (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
variable (hCW : CW93PublishedFiniteStatement31 k R₀)
  (hbase : FiniteQuotient.Recognition.Periodic.Depth.AtLeast R₀ R₀ (Fintype.card I - 1))
  (hMCM : SecondDerivedMCMStalkCover31 R₀ (Fintype.card I - 1))
  (hFF : SecondDerivedMCMStableMaps31 R₀ (Fintype.card I - 1))
variable (hCW' : CW93PublishedFiniteStatement31 k R₁)
  (hbase' : FiniteQuotient.Recognition.Periodic.Depth.AtLeast R₁ R₁ (Fintype.card I' - 1))
  (hMCM' : SecondDerivedMCMStalkCover31 R₁ (Fintype.card I' - 1))
  (hFF' : SecondDerivedMCMStableMaps31 R₁ (Fintype.card I' - 1))
variable (Js : ∀ C : PointRecovery.Morita.Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : PointRecovery.Morita.Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
  (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
  (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)
set_option maxRecDepth 4700

local notation "pL" => canonicalSigmaPrintedFunctorIsEquivOfNamedBuchweitz31 e nz hCW hbase hMCM hFF
local notation "pR" => canonicalSigmaPrintedFunctorIsEquivOfNamedBuchweitz31 e' nz' hCW' hbase' hMCM' hFF'

include Js Jl Ks Kl Ka Kd in
theorem canonicalSigmaPrintedRecoverOfNamedBuchweitz31
    (sq : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (p : OnPerfect (canonicalSigmaPrintedLiteralSingularity31 e nz pL).supported
      (canonicalSigmaPrintedLiteralSingularity31 e' nz' pR).supported) :
    A.normalized.Recovered B.normalized :=
  canonicalSigmaPrintedLiteralRecoverPublished31 A B e e' nz nz' pL pR Js Jl Ks Kl Ka Kd sq p

#print axioms canonicalSigmaPrintedRecoverOfNamedBuchweitz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
