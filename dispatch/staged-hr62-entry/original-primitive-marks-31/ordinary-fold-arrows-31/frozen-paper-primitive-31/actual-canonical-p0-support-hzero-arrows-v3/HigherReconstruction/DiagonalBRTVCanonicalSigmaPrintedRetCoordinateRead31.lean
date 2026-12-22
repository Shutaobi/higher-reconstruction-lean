import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaInc31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedNaturality31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctorMarks31

/-! Typed exact coker coordinates for the original printed retraction.
The two equalities come from the physically checked literal coker
naturality and the definition of its very same folded PV iso. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
local notation "Σ₀" => canonicalSigmaPrintedFunctor31 e nz
local notation "u₀" => canonicalSigmaPrintedPartImageIso31 e nz
local notation "v₀" => canonicalSigmaPrintedPointImageIso31 e nz



local notation "qϟ" => canonicalSigmaPrintedProjection31 k R
private abbrev printedRetWholeHZeroObj31 := (qϟ).obj ⟨rawFrozenPrintedWholeCoh31 e⟩
private abbrev printedRetPartHZeroObj31 := (qϟ).obj ⟨rawFrozenPrintedPartCoh31 e⟩
private abbrev printedRetResidueHZeroObj31 := (qϟ).obj ⟨Coh.residue R⟩
private abbrev printedRetEntryWholeHZeroObj31 :
    Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A) :=
  ⟨frozenPrintedWholeLabel31 A⟩
local notation "W₀" => printedRetWholeHZeroObj31 e
local notation "P₀" => printedRetPartHZeroObj31 e
local notation "K₀" => printedRetResidueHZeroObj31 (k:=k) (R:=R)
local notation "X₀" => printedRetEntryWholeHZeroObj31 A

def canonicalSigmaPrintedWholeCokerImageIso31 : W₀ ≅ (Σ₀).obj (X₀) :=
  (qϟ).mapIso ((foldedPVCoherentIso31 k (Source.presentation A e) A.normalized.chart.hb).symm)

abbrev canonicalSigmaPrintedCoherentRetImage31 : W₀ ⟶ P₀ :=
  (qϟ).map (printedRetOrdinaryArrow31 e)

theorem canonicalSigmaPrintedRetCoordinateSquare31 :
    canonicalSigmaPrintedCoherentRetImage31 e ≫ (u₀).inv =
      (canonicalSigmaPrintedWholeCokerImageIso31 e nz).hom ≫
        (Σ₀).map (canonicalSigmaPrintedRetClass31 A) :=
  canonicalSigmaPrintedRet_natural31 e nz

theorem canonicalPrintedResidueToP0_coordinate31 :
    (show K₀ ⟶ P₀ from canonicalPrintedResidueToP031 e nz) =
      ((v₀).inv ≫ (canonicalSigmaPrintedWholeCokerImageIso31 e nz).inv) ≫
        canonicalSigmaPrintedCoherentRetImage31 e :=
  rfl

#print axioms canonicalSigmaPrintedWholeCokerImageIso31
#print axioms canonicalSigmaPrintedRetCoordinateSquare31
#print axioms canonicalPrintedResidueToP0_coordinate31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
