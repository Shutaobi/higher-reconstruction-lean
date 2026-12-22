import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralComparisonAtPoint31
import HigherReconstruction.DiagonalWalkActualStandardPrintedRecovery31

/-! The original printed reconstruction theorem with the two
comparisons constructed from the exact canonical coherent projections.
A given OnPerfect between the two actual supported enhancements remains
the theorem's cross-chart mathematical input. The named Lowen/Keller
hypotheses are unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open Axis.Residual PointRecovery.Morita.Table.Walk
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch Characteristic.Upper
open Axis.MatrixBar.FirstJet
universe u v w
variable {k I I' : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable (A : Split k I D) (B : Split k I' D')
variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  (e : R₀ ≃ₐ[k] Hyp A.potential) (e' : R₁ ≃ₐ[k] Hyp B.potential)
  (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
  (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
  (hEquiv' : (canonicalSigmaPrintedFunctor31 e' nz').IsEquivalence)
variable (Js : ∀ C : PointRecovery.Morita.Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : PointRecovery.Morita.Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
  (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
  (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)
set_option maxRecDepth 4700


include Js Jl Ks Kl Ka Kd in
theorem canonicalSigmaPrintedLiteralRecoverPublished31
    (sq : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (p : OnPerfect (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).supported
      (canonicalSigmaPrintedLiteralSingularity31 e' nz' hEquiv').supported) :
    A.normalized.Recovered B.normalized :=
  Split.recover_fromPrintedPointsPublished31 A B Js Jl Ks Kl Ka Kd sq
    (canonicalSigmaPrintedLiteralComparisonAtPoint31 e nz hEquiv)
    (canonicalSigmaPrintedLiteralComparisonAtPoint31 e' nz' hEquiv') p

#print axioms canonicalSigmaPrintedLiteralRecoverPublished31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
