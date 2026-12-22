import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroEntryIso31

/-! Compose the fixed natural comparison with the fixed τ identifications
only at the two actual chart labels. These are ambient arrows between
the images under the actual full inclusion, ready to lift to the cut. -/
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

def canonicalPrintedSupportP0AmbientIso31 : (L₀).obj (Xₛ) ≅ (Jₜ).obj (Pₛ) :=
  (canonicalPrintedSupportHZeroEntryIso31 e nz p).app (Xₛ) ≪≫
    canonicalPrintedTauP0Iso31 e nz p

def canonicalPrintedSupportPointAmbientIso31 : (L₀).obj (Yₛ) ≅ (Jₜ).obj (Kₛ) :=
  (canonicalPrintedSupportHZeroEntryIso31 e nz p).app (Yₛ) ≪≫
    canonicalPrintedTauPointIso31 e nz p

#print axioms canonicalPrintedSupportP0AmbientIso31
#print axioms canonicalPrintedSupportPointAmbientIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
