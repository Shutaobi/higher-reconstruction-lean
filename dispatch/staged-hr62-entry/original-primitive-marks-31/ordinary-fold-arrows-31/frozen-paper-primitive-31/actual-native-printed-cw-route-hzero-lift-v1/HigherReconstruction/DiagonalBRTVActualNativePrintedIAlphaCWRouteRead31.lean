import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWOrdinaryHZeroLiftRead31
import HigherReconstruction.DiagonalBRTVActualNativePrintedIAlphaHZeroRead31

/-! The same printed ordinary I_R followed by α is read on exactly
the same native forward route. The inclusion is the existing
whole-cokernel zero-word composite, not a reselected graph arrow. -/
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

local notation "P₀" => rawFrozenPrintedPartCoh31 e
local notation "iα₀" => actualNativePrintedIAlphaR31 e

theorem actualNativePrintedIAlphaCWRouteRead31 :
    (nativeWordCWWordToLiftedHZero31 k (s₀) hCW).map
      (actualNativePrintedIAlphaHZero31 k e) =
    (nativeWordCWOriginalStalkLift31 k (R:=R)).map
      (show (⟨P₀⟩ : OriginalCohCat31 R) ⟶ ⟨κ₀⟩ from iα₀) :=
  nativeWordCWStalkLift_read31 k (s₀) hCW (M:=P₀) (N:=κ₀) iα₀

#print axioms actualNativePrintedIAlphaCWRouteRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
