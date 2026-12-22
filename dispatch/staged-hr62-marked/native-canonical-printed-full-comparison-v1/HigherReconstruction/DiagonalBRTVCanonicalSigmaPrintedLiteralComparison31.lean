import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralComparisonAtPoint31

/-! The actual canonical coherent projection also gives the full Entry
on this one printed presentation, not merely its chosen folded point.
The dg model, fibre and Σ from the at-point comparison are unchanged.
This makes no claim about an arbitrary second presentation of R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
set_option maxRecDepth 4700

def canonicalSigmaPrintedLiteralComparison31 :
    Singularity.Comparison A e (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv) := by
  let s := Source.presentation A e
  let a := Source.regular_fibre A nz
  exact ⟨actualLiteralCanonicalOrlov31 k s a hEquiv,
    actualLiteralCanonicalOrlov_entry31 k s a hEquiv,
    actualLiteralCanonicalKoszul31 k s a hEquiv⟩

#print axioms canonicalSigmaPrintedLiteralComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
