import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroFunctor31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0Coker31

/-! Invert the literal selected α on the same raw printed stalk,
using its actual finite Tate resolution and the established native
word inverse. No inverse or comparison functor is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian MvPowerSeries BoundedCoh BoundedQuotient StalkBounded
open Axis.MatrixBar.FirstJet Source.Raw
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Kₚ" => nativePerfectK31 R
local notation "P₀" => rawFrozenPrintedPartCoh31 e
local notation "C₀" => rawFrozenPrintedWholeCoh31 e
local notation "κ₀" => Coh.residue R
local notation "Q" => wordHZeroChainFunctor31 k (Kₚ)

open SelectedFirstLocalization (selectedArrow)

def actualNativePrintedAlphaHZero31 :
    (⟨object (C₀)⟩ : WordHZeroObj31 k (Kₚ)) ⟶ ⟨object (κ₀)⟩ :=
  (Q).map (selectedArrow (Source.presentation A e) A.normalized.chart.h A.normalized.chart.hb)

theorem actualNativePrintedAlphaHZero_isIso31 (hF : A.normalized.potential ≠ 0) :
    IsIso (actualNativePrintedAlphaHZero31 k e) := by
  unfold actualNativePrintedAlphaHZero31
  rw [wordHZeroChain_selected31 k (Kₚ)
    (Source.presentation A e) A.normalized.chart.h A.normalized.chart.hb]
  exact selectedWordHZero31_isIso_actual k
    (Source.presentation A e) A.normalized.chart.h A.normalized.chart.hb hF

#print axioms actualNativePrintedAlphaHZero31
#print axioms actualNativePrintedAlphaHZero_isIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
