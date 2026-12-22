import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroScope31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0RawFoldClasses31
import HigherReconstruction.DiagonalBRTVTypedFunctorMapRead31

/-! Read the original chart arrows after the original entry embedding,
before the heavy τ target is introduced. These are the exact checked
Fold cycles and their degree-zero classes, not only object matches. -/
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

abbrev canonicalPrintedSupportEntryHZeroFunctor31 (A : Split k I D) :
    Table.OriginalHZeroObj31 (free A.normalized.potential).dg ⥤
      Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A) :=
  (ordinary A.normalized.potential).includeFree.originalHZeroFunctor31

abbrev canonicalPrintedSupportChartFoldHZero31 (A : Split k I D) :
    canonicalPrintedSupportChartHZero31 A ⥤
      Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A) :=
  Singularity.Comparison.originalChartHZeroInclusion31 A ⋙
    canonicalPrintedSupportEntryHZeroFunctor31 A
local notation "Cₑ" => canonicalPrintedSupportChartFoldHZero31 A

def canonicalPrintedSupportFoldIncClassAtChart31 : (Cₑ).obj (Xₛ) ⟶ (Cₑ).obj (Yₛ) :=
  canonicalSigmaPrintedIncClass31 A

def canonicalPrintedSupportFoldRetClassAtChart31 : (Cₑ).obj (Yₛ) ⟶ (Cₑ).obj (Xₛ) :=
  canonicalSigmaPrintedRetClass31 A

theorem canonicalPrintedSupportChartFold_incRead31 :
    typedFunctorMapRead31 (Cₑ) (X:=(Xₛ)) (Y:=(Yₛ)) (canonicalPrintedP0ChartIncClass31 e nz p)
      (canonicalPrintedSupportFoldIncClassAtChart31 e nz p) :=
  canonicalPrintedP0RawFoldIncClass31 A

theorem canonicalPrintedSupportChartFold_retRead31 :
    typedFunctorMapRead31 (Cₑ) (X:=(Yₛ)) (Y:=(Xₛ)) (canonicalPrintedP0ChartRetClass31 e nz p)
      (canonicalPrintedSupportFoldRetClassAtChart31 e nz p) :=
  canonicalPrintedP0RawFoldRetClass31 A

#print axioms canonicalPrintedSupportFoldIncClassAtChart31
#print axioms canonicalPrintedSupportFoldRetClassAtChart31
#print axioms canonicalPrintedSupportChartFold_incRead31
#print axioms canonicalPrintedSupportChartFold_retRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
