import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedRecoverOfNamedBuchweitz31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedOnPerfectOfReferenceBRTV31

/-! Keep the original unmarked Morita input on the two same reference
supports. All formal criteria for using the actual printed objects and
ordinary projections are discharged internally from named assumptions;
the two actual BRTV dg routes and their literal inverse laws are visible.
No chosen lift of an ordinary equivalence is used. -/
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

variable (ψ : actualSYBRTVInverseDGRoute31 k A.normalized.potential R₀)
  (ψ' : actualSYBRTVInverseDGRoute31 k B.normalized.potential R₁)
variable (hψ : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e)
  (Source.regular_fibre A nz) ψ)
  (hψ' : actualSYBRTVInverseCokerLaw31 k (Source.presentation B e')
    (Source.regular_fibre B nz') ψ')

include hCW hbase hMCM hFF hCW' hbase' hMCM' hFF' ψ ψ' hψ hψ' Js Jl Ks Kl Ka Kd in
theorem canonicalSigmaPrintedRecoverOfNamedReferenceMorita31
    (sq : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R₀)).supported
      (actualSYReferenceSingularity31 k (R:=R₁)).supported) :
    A.normalized.Recovered B.normalized :=
  canonicalSigmaPrintedRecoverOfNamedBuchweitz31 A B e e' nz nz'
    hCW hbase hMCM hFF hCW' hbase' hMCM' hFF' Js Jl Ks Kl Ka Kd sq
    (canonicalSigmaPrintedOnPerfectOfReferenceBRTV31 e e' nz nz' pL pR ψ ψ' hψ hψ' p)

#print axioms canonicalSigmaPrintedRecoverOfNamedReferenceMorita31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
