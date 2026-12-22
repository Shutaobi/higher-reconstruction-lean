import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroScope31

/-! The two actual maps of the chart's printed arrows under the fixed
inclusion–Fold–τ composite. Supply both chart objects before applying
the functor; do not infer them by reducing the large target category. -/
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

def canonicalPrintedSupportFoldTauIncChartImage31 :
    (T₀).obj (Xₛ) ⟶ (T₀).obj (Yₛ) :=
  (T₀).map (X:=(Xₛ)) (Y:=(Yₛ)) (canonicalPrintedP0ChartIncClass31 e nz p)

def canonicalPrintedSupportFoldTauRetChartImage31 :
    (T₀).obj (Yₛ) ⟶ (T₀).obj (Xₛ) :=
  (T₀).map (X:=(Yₛ)) (Y:=(Xₛ)) (canonicalPrintedP0ChartRetClass31 e nz p)

#print axioms canonicalPrintedSupportFoldTauIncChartImage31
#print axioms canonicalPrintedSupportFoldTauRetChartImage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
