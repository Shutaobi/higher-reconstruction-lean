import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetCokerPacket31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedPartImage31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedPointImage31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0InSupported31

/-! The two fixed isomorphisms of the same constructed small route in
H⁰: its actual η component followed by the original coker coordinate
at p₀ and the exact published α at the whole point. -/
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

def canonicalPrintedTauP0Iso31 :
    (Hτ).obj (⟨frozenPrintedPartLabel31 A⟩ : Cₘ) ≅ P₀ :=
  (ητ).app (⟨frozenPrintedPartLabel31 A⟩ : Cₘ) ≪≫ canonicalSigmaPrintedPartImageIso31 e nz

def canonicalPrintedTauPointIso31 :
    (Hτ).obj (⟨frozenPrintedWholeLabel31 A⟩ : Cₘ) ≅ K₀ :=
  (ητ).app (⟨frozenPrintedWholeLabel31 A⟩ : Cₘ) ≪≫ canonicalSigmaPrintedPointImageIso31 e nz

#print axioms canonicalPrintedTauP0Iso31
#print axioms canonicalPrintedTauPointIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
