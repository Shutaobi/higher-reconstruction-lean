import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralNativeMatches31
import HigherReconstruction.DiagonalBRTVReplete

/-! For an existing marked dg route into the actual constructed
literal chart, keeping the same route, carry the original Fold point
or the actual coherent κ label interchangeably. No dg lift of Σ and
no new route is built here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
set_option maxRecDepth 4700

variable [IsLocalRing R]

theorem canonicalSigmaPrintedLiteralRouteCarriesPointIff31
    {C : PointRecovery.Morita.Category.{u,u,u+1} k}
    (rho : Route C (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).model)
    (X : C.Obj) :
    rho.carries X (frozenPrintedWholeLabel31 A) ↔
      rho.carries X ((canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.atModule (Coh.residue R)) := by
  let a := Table.Match.refl C.dg X
  let b := canonicalSigmaPrintedLiteralPointMatch31 e nz hEquiv
  exact ⟨rho.replete a b, rho.replete a b.rev⟩

#print axioms canonicalSigmaPrintedLiteralRouteCarriesPointIff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
