import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWOrdinaryHZeroLiftRead31
import HigherReconstruction.DiagonalBRTVActualNativePrintedAlphaHZeroIso31

/-! The literal native qα goes to the Hom lift of its actual
original Θ. Both source labels are raw printed stalk labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian MvPowerSeries BoundedCoh BoundedQuotient StalkBounded
open Axis.MatrixBar.FirstJet Source.Raw
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (hCW : CW93PublishedFiniteStatement31 k R)
attribute [local irreducible] Source.presentation
local notation "s₀" => Source.presentation A e
local notation "κ₀" => Coh.residue R

local notation "C₀" => rawFrozenPrintedWholeCoh31 e
local notation "α₀" => (s₀).comparison A.normalized.chart.h A.normalized.chart.hb

theorem actualNativePrintedAlphaCWRouteRead31 :
    (nativeWordCWWordToLiftedHZero31 k (s₀) hCW).map
      (actualNativePrintedAlphaHZero31 k e) =
    (nativeWordCWOriginalStalkLift31 k (R:=R)).map
      (show (⟨C₀⟩ : OriginalCohCat31 R) ⟶ ⟨κ₀⟩ from α₀) :=
  nativeWordCWStalkLift_read31 k (s₀) hCW (M:=C₀) (N:=κ₀) α₀

#print axioms actualNativePrintedAlphaCWRouteRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
