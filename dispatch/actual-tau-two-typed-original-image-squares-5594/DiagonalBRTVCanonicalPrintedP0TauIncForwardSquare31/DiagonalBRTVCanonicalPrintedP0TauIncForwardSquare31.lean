import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauArrowImages31
import HigherReconstruction.DiagonalBRTVNatIsoMarkedSquare31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedForwardSquares31

/-! Use the already checked exact Σ square and the actual τ η at
the unchanged two printed endpoints; no new ordinary equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation
variable (p : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
    (F:=A.normalized.potential) (Source.presentation A e))
local notation "a₀" => Source.regular_fibre A nz
private abbrev printedChartTauHZeroFunctor31 :=
  (p.cokerRoute31 (a₀)).originalHZeroEquiv31.functor
local notation "Hτ" => printedChartTauHZeroFunctor31 e nz p
local notation "ητ" => p.cokerEta31 (a₀)
local notation "Cₘ" => Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)
local notation "Cϟ" => canonicalSigmaPrintedHZeroTarget31 k R
private abbrev printedTauP0AmbientObj31 : Cϟ := ⟨canonicalPrintedP0AmbientLabel31 e⟩
private abbrev printedTauResidueAmbientObj31 : Cϟ := ⟨(Srefc).residue⟩
local notation "P₀" => printedTauP0AmbientObj31 e
local notation "K₀" => printedTauResidueAmbientObj31 (k:=k) (R:=R)

local notation "Σ₀" => canonicalSigmaPrintedFunctor31 e nz
local notation "u₀" => canonicalSigmaPrintedPartImageIso31 e nz
local notation "v₀" => canonicalSigmaPrintedPointImageIso31 e nz
local notation "uτ" => canonicalPrintedTauP0Iso31 e nz p
local notation "vτ" => canonicalPrintedTauPointIso31 e nz p
private abbrev printedTauAmbientInc31 : P₀ ⟶ K₀ := canonicalPrintedSupportedP0Inc31 e nz
private abbrev printedTauAmbientRet31 : K₀ ⟶ P₀ := canonicalPrintedSupportedP0Ret31 e nz
local notation "I₀" => printedTauAmbientInc31 e nz
local notation "R₀" => printedTauAmbientRet31 e nz


theorem canonicalPrintedTauP0IncForwardSquare31 :
    (canonicalPrintedTauP0IncImage31 e nz p) ≫ (vτ).hom = (uτ).hom ≫ I₀ :=
  natIso_markedForwardSquare31
    (F:=(Hτ)) (G:=(Σ₀))
    (X:=(⟨frozenPrintedPartLabel31 A⟩ : Cₘ)) (Y:=(⟨frozenPrintedWholeLabel31 A⟩ : Cₘ))
    (P:=P₀) (K:=K₀) (ητ) (canonicalSigmaPrintedIncClass31 A)
    (u₀) (v₀) I₀ (canonicalSigmaPrintedIncForwardSquare31 e nz)

#print axioms canonicalPrintedTauP0IncForwardSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
