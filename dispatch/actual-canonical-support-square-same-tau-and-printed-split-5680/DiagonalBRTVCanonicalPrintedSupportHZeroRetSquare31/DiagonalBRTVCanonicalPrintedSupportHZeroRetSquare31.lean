import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroMarks31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportFoldTauMaps31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauForwardSquares31
import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroMarkedRead31

/-! The original printed retraction in the supported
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
local notation "Jₜ" => canonicalPrintedSupportHZeroInclusion31 k R
local notation "Xₛ" => canonicalPrintedSupportPrimitiveSource31 e nz p
local notation "Yₛ" => canonicalPrintedSupportPointSource31 A
local notation "Pₛ" => canonicalPrintedSupportPrimitiveTarget31 e nz
local notation "Kₛ" => canonicalPrintedSupportPointTarget31 k R
local notation "L₀" => canonicalPrintedSupportAmbientHZero31 e nz p
local notation "T₀" => canonicalPrintedSupportFoldTauHZero31 e nz p

local notation "fₛ" => canonicalPrintedP0ChartRetClass31 e nz p
local notation "jₛ" => canonicalPrintedSupportRetHZero31 e nz

theorem canonicalPrintedSupportHZeroRetSquare31 :
    (Fₛ).map (X:=(Yₛ)) (Y:=(Xₛ)) (fₛ) ≫ (canonicalPrintedSupportP0Iso31 e nz p).hom =
      (canonicalPrintedSupportPointIso31 e nz p).hom ≫ (jₛ) := by
  let a : (T₀).obj (Yₛ) ≅ (Jₜ).obj (Kₛ) := canonicalPrintedTauPointIso31 e nz p
  let b : (T₀).obj (Xₛ) ≅ (Jₜ).obj (Pₛ) := canonicalPrintedTauP0Iso31 e nz p
  let g : (T₀).obj (Yₛ) ⟶ (T₀).obj (Xₛ) := canonicalPrintedSupportFoldTauRetAtChart31 e nz p
  have h : g ≫ b.hom = a.hom ≫ (Jₜ).map (X:=(Kₛ)) (Y:=(Pₛ)) (jₛ) :=
    canonicalPrintedTauP0RetForwardSquare31 e nz p
  exact Slice.originalHZeroCut_markedForwardSquare_of_read31 (Srefc).model
    ((Srefc).model.dg.Hull (Srefc).residue)
    (F:=(Fₛ)) (G:=(T₀)) (X:=(Yₛ)) (Y:=(Xₛ)) (T:=(Kₛ)) (U:=(Pₛ))
    (canonicalPrintedSupportHZeroEntryIso31 e nz p) (fₛ) a b (jₛ) g
    (canonicalPrintedSupportFoldTau_retMap31 e nz p) h

#print axioms canonicalPrintedSupportHZeroRetSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
