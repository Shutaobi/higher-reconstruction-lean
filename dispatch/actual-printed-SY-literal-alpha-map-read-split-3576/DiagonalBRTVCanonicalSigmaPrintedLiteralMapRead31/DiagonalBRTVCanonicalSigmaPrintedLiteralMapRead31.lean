import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralAtModule31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaInc31

/-! Read every ordinary map in the actual H3 model as the exact fixed
inverse Σ on the already audited ordinary canonical projection.
Specialize to the literally printed coherent arrow α∘i, not an asserted
or chosen representative of any other map. -/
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

theorem canonicalSigmaPrintedLiteralMapRead31 {X Y : Coh R}
    (f : X.M →ₗ[R] Y.M) :
    (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.fromMap (M:=X) (N:=Y) f =
      (letI := hEquiv
       (canonicalSigmaPrintedEquivalence31 e nz).inverse.map
         ((canonicalSigmaPrintedProjection31 k R).map
           (show (⟨X⟩ : OriginalCohCat31 R) ⟶ ⟨Y⟩ from f))) :=
  actualLiteralCanonicalProjection_read31 k (Source.presentation A e)
    (Source.regular_fibre A nz) hEquiv f

variable [IsLocalRing R]

abbrev canonicalSigmaPrintedLiteralAlphaIncArrow31 :
    (⟨(canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.atModule
      (rawFrozenPrintedPartCoh31 e)⟩ :
      Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)) ⟶
      ⟨(canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.atModule (Coh.residue R)⟩ :=
  (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.fromMap
    (M:=rawFrozenPrintedPartCoh31 e) (N:=Coh.residue R) (canonicalSigmaPrintedSelectedAlphaArrow31 e)

#print axioms canonicalSigmaPrintedLiteralMapRead31
#print axioms canonicalSigmaPrintedLiteralAlphaIncArrow31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
