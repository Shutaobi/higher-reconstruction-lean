import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroMarkedPackedAfter31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedTauP0LiteralMapRead31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauIncForwardSquare31

/-! Package the already verified printed inclusion square over
the literal Fold labels. The ambient arrow is the 5594 image (not a
new map): its definitional degree-zero map read is checked separately. -/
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
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

local notation "Hτ" => canonicalPrintedTauLiteralHZero31 e nz p
local notation "Cₘ" => Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)
local notation "Cϟ" => canonicalSigmaPrintedHZeroTarget31 k R

private abbrev printedTauP0AmbientObj31 : Cϟ := ⟨canonicalPrintedP0AmbientLabel31 e⟩
private abbrev printedTauResidueAmbientObj31 : Cϟ := ⟨(Srefc).residue⟩
local notation "P₀" => printedTauP0AmbientObj31 e
local notation "K₀" => printedTauResidueAmbientObj31 (k:=k) (R:=R)
private abbrev knownAmbientInc31 : P₀ ⟶ K₀ := canonicalPrintedSupportedP0Inc31 e nz

def canonicalPrintedTauP0IncMarkedPacket31 :=
  typedFunctorMarkedSquare_of_read31 (Hτ)
    (X:=(⟨frozenPrintedPartLabel31 A⟩ : Cₘ)) (Y:=(⟨frozenPrintedWholeLabel31 A⟩ : Cₘ))
    (P:=(P₀)) (Q:=(K₀))
    (canonicalSigmaPrintedIncClass31 A)
    (canonicalPrintedTauP0Iso31 e nz p) (canonicalPrintedTauPointIso31 e nz p)
    (knownAmbientInc31 e nz) (canonicalPrintedTauP0IncImage31 e nz p)
    (canonicalPrintedTauP0IncLiteralMapRead31 e nz p)
    (canonicalPrintedTauP0IncForwardSquare31 e nz p)

#print axioms canonicalPrintedTauP0IncMarkedPacket31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
