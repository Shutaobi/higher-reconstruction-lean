import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralRecoverPublished31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedOnPerfectOfReferenceBRTV31
import HigherReconstruction.DiagonalBRTVActualSYBRTVInverseCokerLaw31

/-! Use the same supplied actual BRTV dg route and its literal
inverse-cokernel law both for the ordinary projection equivalence
and for the supported dg transport. This removes the redundant
alternative CW/Buchweitz premises, not the actual BRTV comparison
or its agreement with the exact odd-to-even cokernel. -/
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
variable (Js : ∀ C : PointRecovery.Morita.Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : PointRecovery.Morita.Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
  (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
  (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)
set_option maxRecDepth 4700

variable (ψ : actualSYBRTVInverseDGRoute31 k A.normalized.potential R₀)
  (ψ' : actualSYBRTVInverseDGRoute31 k B.normalized.potential R₁)
variable (hψ : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e)
  (Source.regular_fibre A nz) ψ)
  (hψ' : actualSYBRTVInverseCokerLaw31 k (Source.presentation B e')
    (Source.regular_fibre B nz') ψ')

include Js Jl Ks Kl Ka Kd ψ ψ' hψ hψ' in
theorem canonicalSigmaPrintedRecoverOfBRTVInverseLaw31
    (sq : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R₀)).supported
      (actualSYReferenceSingularity31 k (R:=R₁)).supported) :
    A.normalized.Recovered B.normalized := by
  let qL : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence :=
    actualSYBRTVCokerEquivFromInverseLaw31 k (Source.presentation A e)
      (Source.regular_fibre A nz) ψ hψ
  let qR : (canonicalSigmaPrintedFunctor31 e' nz').IsEquivalence :=
    actualSYBRTVCokerEquivFromInverseLaw31 k (Source.presentation B e')
      (Source.regular_fibre B nz') ψ' hψ'
  exact canonicalSigmaPrintedLiteralRecoverPublished31 A B e e' nz nz' qL qR Js Jl Ks Kl Ka Kd sq
    (canonicalSigmaPrintedOnPerfectOfReferenceBRTV31 e e' nz nz' qL qR ψ ψ' hψ hψ' p)

#print axioms canonicalSigmaPrintedRecoverOfBRTVInverseLaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
