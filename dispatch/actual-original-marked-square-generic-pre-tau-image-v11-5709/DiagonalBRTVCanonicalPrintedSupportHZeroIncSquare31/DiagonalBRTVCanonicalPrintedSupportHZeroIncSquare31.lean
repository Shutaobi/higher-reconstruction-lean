import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroMarks31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportChartFoldClasses31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauForwardSquares31
import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroMarkedAfter31

/-! The original printed inclusion in the supported
comparison, using the typed read of the very same original τ. -/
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
local notation "Fₛ" => canonicalPrintedSupportHZeroFunctor31 A e nz p
local notation "Xₛ" => canonicalPrintedSupportPrimitiveSource31 e nz p
local notation "Yₛ" => canonicalPrintedSupportPointSource31 A
local notation "Pₛ" => canonicalPrintedSupportPrimitiveTarget31 e nz
local notation "Kₛ" => canonicalPrintedSupportPointTarget31 k R

local notation "fₛ" => canonicalPrintedP0ChartIncClass31 e nz p
local notation "jₛ" => canonicalPrintedSupportIncHZero31 e nz

theorem canonicalPrintedSupportHZeroIncSquare31 :
    (Fₛ).map (X:=(Xₛ)) (Y:=(Yₛ)) (fₛ) ≫ (canonicalPrintedSupportPointIso31 e nz p).hom =
      (canonicalPrintedSupportP0Iso31 e nz p).hom ≫ (jₛ) := by
  have hs := Slice.originalHZeroCut_markedForwardSquare_of_after31 (Srefc).model
      ((Srefc).model.dg.Hull (Srefc).residue)
      (F:=(Fₛ)) (X:=(Xₛ)) (Y:=(Yₛ)) (T:=(Pₛ)) (U:=(Kₛ))
      (Singularity.Comparison.originalChartHZeroInclusion31 A)
      (canonicalPrintedSupportEntryHZeroFunctor31 A) (canonicalPrintedSupportTauHZero31 e nz p)
      (canonicalPrintedSupportHZeroEntryIso31 e nz p)
      (fₛ) (canonicalPrintedSupportFoldIncClassAtChart31 e nz p)
      (canonicalPrintedSupportChartFold_incRead31 e nz p)
      (canonicalPrintedTauP0Iso31 e nz p) (canonicalPrintedTauPointIso31 e nz p) (jₛ)
      (canonicalPrintedTauP0IncForwardSquare31 e nz p)
  exact hs

#print axioms canonicalPrintedSupportHZeroIncSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
