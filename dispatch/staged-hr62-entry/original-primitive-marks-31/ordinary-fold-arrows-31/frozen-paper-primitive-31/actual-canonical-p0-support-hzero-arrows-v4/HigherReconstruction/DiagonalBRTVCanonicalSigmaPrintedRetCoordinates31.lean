import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaInc31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctorMarks31

/-! Freeze the exact raw and folded H⁰ endpoints before trying to
compose the old printed retraction or evaluate the literal Σ map. -/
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

abbrev canonicalSigmaPrintedRetWholeObj31 := (qϟ).obj ⟨rawFrozenPrintedWholeCoh31 e⟩
abbrev canonicalSigmaPrintedRetPartObj31 := (qϟ).obj ⟨rawFrozenPrintedPartCoh31 e⟩
abbrev canonicalSigmaPrintedRetResidueObj31 := (qϟ).obj ⟨Coh.residue R⟩
abbrev canonicalSigmaPrintedRetEntryObj31 := (qϟ).obj ⟨canonicalSigmaPrintedWholeEntry31 e⟩

def canonicalSigmaPrintedWholeCokerImageIso31 (_nz : A.potential ≠ 0) :
    canonicalSigmaPrintedRetWholeObj31 e ≅ canonicalSigmaPrintedRetEntryObj31 e :=
  (qϟ).mapIso ((foldedPVCoherentIso31 k (Source.presentation A e) A.normalized.chart.hb).symm)

abbrev canonicalSigmaPrintedCoherentRetImage31 :
    canonicalSigmaPrintedRetWholeObj31 e ⟶ canonicalSigmaPrintedRetPartObj31 e :=
  (qϟ).map (printedRetOrdinaryArrow31 e)

abbrev canonicalSigmaPrintedRetPVInv31 :
    canonicalSigmaPrintedRetResidueObj31 (k:=k) (R:=R) ⟶ canonicalSigmaPrintedRetEntryObj31 e :=
  (v₀).inv

#print axioms canonicalSigmaPrintedWholeCokerImageIso31
#print axioms canonicalSigmaPrintedRetPVInv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
