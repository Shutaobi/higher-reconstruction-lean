import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroMarkedPackedAfter31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedTauP0LiteralMapRead31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauRetForwardSquare31

/-! Package the already verified printed retraction square over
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
private abbrev knownAmbientRet31 : K₀ ⟶ P₀ := canonicalPrintedSupportedP0Ret31 e nz

def canonicalPrintedTauP0RetMarkedPacket31 :=
  typedFunctorMarkedSquare_of_read31 (Hτ)
    (X:=(⟨frozenPrintedWholeLabel31 A⟩ : Cₘ)) (Y:=(⟨frozenPrintedPartLabel31 A⟩ : Cₘ))
    (P:=(K₀)) (Q:=(P₀))
    (canonicalSigmaPrintedRetClass31 A)
    (canonicalPrintedTauPointIso31 e nz p) (canonicalPrintedTauP0Iso31 e nz p)
    (knownAmbientRet31 e nz) (canonicalPrintedTauP0RetImage31 e nz p)
    (canonicalPrintedTauP0RetLiteralMapRead31 e nz p)
    (canonicalPrintedTauP0RetForwardSquare31 e nz p)

#print axioms canonicalPrintedTauP0RetMarkedPacket31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
