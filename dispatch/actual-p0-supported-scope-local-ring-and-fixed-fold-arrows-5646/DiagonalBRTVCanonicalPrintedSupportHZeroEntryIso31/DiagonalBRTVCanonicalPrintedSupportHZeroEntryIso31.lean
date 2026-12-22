import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroScope31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedThroughEntryHZeroNorm31

/-! Restrict exactly the verified through-to-entry natural isomorphism;
the full-cut functor square comes from the same route, not a new match. -/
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

def canonicalPrintedSupportHZeroEntryIso31 : (L₀) ≅ (T₀) :=
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p
  let J := Singularity.Comparison.originalChartHZeroInclusion31 A
  eqToIso (U.originalSupportHZeroFunctor_fac31 nz) ≪≫
    Functor.isoWhiskerLeft J (canonicalPrintedThroughHZeroEntryIso31 e nz p)

#print axioms canonicalPrintedSupportHZeroEntryIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
