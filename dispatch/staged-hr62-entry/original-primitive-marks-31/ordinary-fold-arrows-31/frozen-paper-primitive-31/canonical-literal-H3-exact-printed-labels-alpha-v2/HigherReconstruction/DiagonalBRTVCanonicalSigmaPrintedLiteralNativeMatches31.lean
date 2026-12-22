import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralAtModule31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedNativeMatches31

/-! Closed witnesses carried by the already audited i/p/α diagram
have endpoints in the actual constructed H3 chart singularity. This is
an object match, not an extension of the ordinary equivalence to a dg route. -/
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

def canonicalSigmaPrintedLiteralPointMatch31 :
    (canonicalSigmaPrintedInputTable31 A).Match
      (frozenPrintedWholeLabel31 A)
      ((canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.atModule (Coh.residue R)) := by
  letI := hEquiv
  exact canonicalSigmaPrintedPointNativeMatch31 e nz

def canonicalSigmaPrintedLiteralPartMatch31 :
    (canonicalSigmaPrintedInputTable31 A).Match
      (frozenPrintedPartLabel31 A)
      ((canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.atModule
        (rawFrozenPrintedPartCoh31 e)) := by
  letI := hEquiv
  exact canonicalSigmaPrintedPartNativeMatch31 e nz

#print axioms canonicalSigmaPrintedLiteralPointMatch31
#print axioms canonicalSigmaPrintedLiteralPartMatch31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
