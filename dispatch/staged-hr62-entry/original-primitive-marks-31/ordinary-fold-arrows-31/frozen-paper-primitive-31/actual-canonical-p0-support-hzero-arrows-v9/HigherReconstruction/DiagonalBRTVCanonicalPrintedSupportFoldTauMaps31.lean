import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportChartFoldClasses31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportFoldTauChartArrowImages31

/-! Apply the typed ordinary map congruence to the exact original
source read. The chosen target is the very same τ, and both its
arguments are already typed in the original literal Fold category. -/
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

local notation "Cₑ" => canonicalPrintedSupportChartFoldHZero31 A
local notation "Hτ" => canonicalPrintedSupportTauHZero31 e nz p

def canonicalPrintedSupportFoldTauIncAtChart31 : (T₀).obj (Xₛ) ⟶ (T₀).obj (Yₛ) :=
  (Hτ).map (X:=(Cₑ).obj (Xₛ)) (Y:=(Cₑ).obj (Yₛ)) (canonicalPrintedSupportFoldIncClassAtChart31 e nz p)

def canonicalPrintedSupportFoldTauRetAtChart31 : (T₀).obj (Yₛ) ⟶ (T₀).obj (Xₛ) :=
  (Hτ).map (X:=(Cₑ).obj (Yₛ)) (Y:=(Cₑ).obj (Xₛ)) (canonicalPrintedSupportFoldRetClassAtChart31 e nz p)

theorem canonicalPrintedSupportFoldTau_incMap31 :
    typedFunctorMapRead31 (T₀) (X:=(Xₛ)) (Y:=(Yₛ)) (canonicalPrintedP0ChartIncClass31 e nz p)
      (canonicalPrintedSupportFoldTauIncAtChart31 e nz p) :=
  typedFunctorMapRead_after31 (Singularity.Comparison.originalChartHZeroInclusion31 A)
    (canonicalPrintedSupportEntryHZeroFunctor31 A) (Hτ) (X:=(Xₛ)) (Y:=(Yₛ))
    (canonicalPrintedP0ChartIncClass31 e nz p) (canonicalPrintedSupportFoldIncClassAtChart31 e nz p)
    (canonicalPrintedSupportChartFold_incRead31 e nz p)

theorem canonicalPrintedSupportFoldTau_retMap31 :
    typedFunctorMapRead31 (T₀) (X:=(Yₛ)) (Y:=(Xₛ)) (canonicalPrintedP0ChartRetClass31 e nz p)
      (canonicalPrintedSupportFoldTauRetAtChart31 e nz p) :=
  typedFunctorMapRead_after31 (Singularity.Comparison.originalChartHZeroInclusion31 A)
    (canonicalPrintedSupportEntryHZeroFunctor31 A) (Hτ) (X:=(Yₛ)) (Y:=(Xₛ))
    (canonicalPrintedP0ChartRetClass31 e nz p) (canonicalPrintedSupportFoldRetClassAtChart31 e nz p)
    (canonicalPrintedSupportChartFold_retRead31 e nz p)

#print axioms canonicalPrintedSupportFoldTauIncAtChart31
#print axioms canonicalPrintedSupportFoldTauRetAtChart31
#print axioms canonicalPrintedSupportFoldTau_incMap31
#print axioms canonicalPrintedSupportFoldTau_retMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
