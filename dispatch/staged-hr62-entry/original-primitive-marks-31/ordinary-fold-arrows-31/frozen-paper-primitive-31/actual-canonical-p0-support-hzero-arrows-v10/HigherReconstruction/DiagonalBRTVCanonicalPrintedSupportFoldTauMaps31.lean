import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportChartFoldClasses31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportFoldTauChartArrowImages31
import HigherReconstruction.DiagonalBRTVTypedFunctorMapReadPacket31

/-! The actual marked chart arrows under the original through
normalization. All dependent target expressions are inferred from
the abstract packet instantiated at the verified pre-τ read, without
writing a concrete map or target-Hom conversion here. -/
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
local notation "Jₜ" => canonicalPrintedSupportHZeroInclusion31 k R
local notation "Xₛ" => canonicalPrintedSupportPrimitiveSource31 e nz p
local notation "Yₛ" => canonicalPrintedSupportPointSource31 A
local notation "Pₛ" => canonicalPrintedSupportPrimitiveTarget31 e nz
local notation "Kₛ" => canonicalPrintedSupportPointTarget31 k R
local notation "L₀" => canonicalPrintedSupportAmbientHZero31 e nz p
local notation "T₀" => canonicalPrintedSupportFoldTauHZero31 e nz p

local notation "Hτ" => canonicalPrintedSupportTauHZero31 e nz p

def canonicalPrintedSupportFoldTauIncPacket31 :=
  typedFunctorMapReadPacket_after31 (Singularity.Comparison.originalChartHZeroInclusion31 A)
    (canonicalPrintedSupportEntryHZeroFunctor31 A) (Hτ)
    (X:=(Xₛ)) (Y:=(Yₛ)) (canonicalPrintedP0ChartIncClass31 e nz p)
    (canonicalPrintedSupportFoldIncClassAtChart31 e nz p) (canonicalPrintedSupportChartFold_incRead31 e nz p)

def canonicalPrintedSupportFoldTauRetPacket31 :=
  typedFunctorMapReadPacket_after31 (Singularity.Comparison.originalChartHZeroInclusion31 A)
    (canonicalPrintedSupportEntryHZeroFunctor31 A) (Hτ)
    (X:=(Yₛ)) (Y:=(Xₛ)) (canonicalPrintedP0ChartRetClass31 e nz p)
    (canonicalPrintedSupportFoldRetClassAtChart31 e nz p) (canonicalPrintedSupportChartFold_retRead31 e nz p)

abbrev canonicalPrintedSupportFoldTauIncAtChart31 :=
  (canonicalPrintedSupportFoldTauIncPacket31 e nz p).arrow

abbrev canonicalPrintedSupportFoldTauRetAtChart31 :=
  (canonicalPrintedSupportFoldTauRetPacket31 e nz p).arrow

abbrev canonicalPrintedSupportFoldTau_incMap31 :=
  (canonicalPrintedSupportFoldTauIncPacket31 e nz p).read

abbrev canonicalPrintedSupportFoldTau_retMap31 :=
  (canonicalPrintedSupportFoldTauRetPacket31 e nz p).read

#print axioms canonicalPrintedSupportFoldTauIncPacket31
#print axioms canonicalPrintedSupportFoldTauRetPacket31
#print axioms canonicalPrintedSupportFoldTau_incMap31
#print axioms canonicalPrintedSupportFoldTau_retMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
